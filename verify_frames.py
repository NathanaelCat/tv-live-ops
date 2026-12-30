#!/usr/bin/env python3
"""
Capture 1 live frame from top streams of the 12 core channels in out/master_live.m3u
(plus #2 backup of CCTV-1/2/3) and stitch them into frames/verify_grid.png for visual
watermark inspection.
"""
from __future__ import annotations

import concurrent.futures
import math
import re
import subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
M3U = ROOT / "out" / "master_live.m3u"
FRAMES = ROOT / "frames"
FRAMES.mkdir(parents=True, exist_ok=True)

TARGETS = [
    ("CCTV-1", "CCTV-1", 2),
    ("CCTV-2", "CCTV-2", 2),
    ("CCTV-3", "CCTV-3", 2),
    ("CCTV-5", "CCTV-5", 1),
    ("CCTV-6", "CCTV-6", 1),
    ("CCTV-8", "CCTV-8", 1),
    ("CCTV-13", "CCTV-13", 1),
    ("山西卫视", "Shanxi", 1),
    ("湖南卫视", "Hunan", 1),
    ("浙江卫视", "Zhejiang", 1),
    ("东方卫视", "Dragon", 1),
    ("河北卫视", "Hebei", 1),
]

def load_m3u() -> dict[str, list[str]]:
    by_ch: dict[str, list[str]] = defaultdict(list)
    cur = ""
    for line in M3U.read_text(encoding="utf-8").splitlines():
        if line.startswith("#EXTINF:"):
            cur = line.rsplit(",", 1)[-1].strip()
        elif line.startswith("http") and cur:
            by_ch[cur].append(line.strip())
    return by_ch

def capture_one(item: tuple[int, str, str, str]) -> tuple[int, str, str, Path | None, str]:
    idx, label, url, out_name = item
    out_path = FRAMES / out_name
    if out_path.exists():
        out_path.unlink()
    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
        "-user_agent", "okhttp/3.12.13",
        "-rw_timeout", "6000000",
        "-i", url,
        "-vframes", "1",
        "-vf", "scale=480:270:force_original_aspect_ratio=decrease,pad=480:270:(ow-iw)/2:(oh-ih)/2,setsar=1",
        str(out_path),
    ]
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=12)
        if res.returncode == 0 and out_path.exists() and out_path.stat().st_size > 1000:
            return idx, label, url, out_path, "ok"
        return idx, label, url, None, (res.stderr.strip() or f"rc={res.returncode}")[:120]
    except Exception as exc:
        return idx, label, url, None, str(exc)[:120]

def build_grid(results: list[tuple[int, str, str, Path | None, str]], grid_path: Path) -> None:
    try:
        from PIL import Image, ImageDraw, ImageFont
        W, H = 480, 270
        cols = 4
        rows = math.ceil(len(results) / cols)
        canvas = Image.new("RGB", (W * cols, H * rows), (24, 24, 24))
        draw = ImageDraw.Draw(canvas)
        try:
            font = ImageFont.truetype("arial.ttf", 20)
        except Exception:
            font = ImageFont.load_default()
        for pos, (idx, label, url, path, status) in enumerate(results):
            r, c = divmod(pos, cols)
            x, y = c * W, r * H
            if path and path.exists():
                im = Image.open(path).convert("RGB").resize((W, H))
                canvas.paste(im, (x, y))
            else:
                draw.rectangle([x, y, x + W - 1, y + H - 1], fill=(70, 20, 20))
                draw.text((x + 12, y + 120), f"FAIL: {status[:38]}", fill=(255, 220, 220), font=font)
            # Bottom banner so top-left / top-right TV watermarks stay 100% uncovered!
            draw.rectangle([x, y + H - 30, x + W, y + H], fill=(0, 0, 0))
            short_host = re.sub(r"^https?://", "", url)[:40]
            draw.text((x + 8, y + H - 25), f"{label} | {short_host}", fill=(255, 255, 100), font=font)
        canvas.save(grid_path)
        return
    except ImportError:
        pass

    # Fallback without PIL: stitch valid frames via ffmpeg drawtext + xstack/tile
    ok_paths = []
    for idx, label, url, path, status in results:
        if path and path.exists():
            labeled = FRAMES / f"lbl_{idx:02d}.png"
            subprocess.run([
                "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
                "-i", str(path),
                "-vf", f"drawbox=x=0:y=ih-32:w=iw:h=32:color=black@0.85:t=fill,drawtext=fontfile='C\\:/Windows/Fonts/arial.ttf':text='{label}':x=10:y=h-25:fontsize=20:fontcolor=yellow",
                str(labeled),
            ], timeout=10)
            if labeled.exists():
                ok_paths.append(labeled)
    if ok_paths:
        rows = math.ceil(len(ok_paths) / 4)
        inputs = []
        for p in ok_paths:
            inputs += ["-i", str(p)]
        # Pad count to 4*rows with blank if needed using concat + tile
        filter_str = f"concat=n={len(ok_paths)}:v=1:a=0,tile=4x{rows}"
        subprocess.run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error"] + inputs + ["-filter_complex", filter_str, str(grid_path)], timeout=20)

def main() -> None:
    by_ch = load_m3u()
    jobs = []
    idx = 0
    for ch_name, ascii_name, count in TARGETS:
        urls = by_ch.get(ch_name, [])
        for k in range(min(count, len(urls))):
            idx += 1
            jobs.append((idx, f"{ascii_name} #{k+1}", urls[k], f"{idx:02d}_{ascii_name}_{k+1}.png"))

    print(f"Capturing {len(jobs)} live frames with ffmpeg (8 concurrent)...")
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        for res in ex.map(capture_one, jobs):
            results.append(res)
            _, label, url, path, status = res
            print(f"  [{'OK  ' if path else 'FAIL'}] {label:14s} | {url[:65]} | {status}")

    grid = FRAMES / "verify_grid.png"
    build_grid(results, grid)
    ok_n = sum(1 for r in results if r[3] is not None)
    print(f"\nGrid saved: {grid} ({ok_n}/{len(results)} frames captured, {grid.stat().st_size if grid.exists() else 0} bytes)")

if __name__ == "__main__":
    main()
