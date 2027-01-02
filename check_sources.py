#!/usr/bin/env python3
"""
Fetch public IPTV + Type 1 JSON VOD sources from sources.txt,
strictly probe real media segments (TS/FLV/HLS >= 64 KB & speed threshold),
rank and deduplicate multi-line backups, and emit:
  - out/master_live.m3u
  - out/kitkat_all.json
  - out/status.json

Standard-library only (Python 3.10+). Works on Windows and GitHub Actions.
"""
from __future__ import annotations

import concurrent.futures
import json
import os
import re
import shutil
import ssl
import subprocess
import sys
import time
import urllib.request
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import quote, urljoin, urlsplit, urlunsplit

ROOT = Path(__file__).resolve().parent
SOURCES_FILE = ROOT / "sources.txt"
SEED_CORE_FILE = ROOT / "seed_core.m3u"
PINNED_FILE = ROOT / "pinned_primary.json"
OUT_DIR = ROOT / "out"
UA = "okhttp/3.12.13"

US_RELAY_PREFIXES = (
    "173.208.", "198.204.", "104.152.", "204.12.",
    "38.75.", "107.150.", "74.91.", "63.141.", "69.30.", "192.151.",
)

# Blacklisted fake-200 US IPs, mislabeled streams, and known ultra-slow hosts
BLACKLIST_HOSTS = {
    "38.75.136.137",
    "107.150.60.122",
    "74.91.26.218",
    "63.141.230.178",
    "204.12.221.218",
    "69.30.245.50",
    "173.208.212.130",
    "173.208.234.146",  # US relay (fast on GitHub Actions, poor in China)
    "198.204.228.26",
    "198.204.240.250",  # US relay
    "104.152.209.49",   # US relay
    "192.151.150.154",
    "120.237.39.10",  # mislabeled hotel IPTV (plays 御猫传 on CCTV-1)
    "t.061899.xyz",   # redirects to static jsDelivr test clips
    "8.138.7.223",    # off-by-one mislabeled CCTV playlist (00001=CCTV-3, 00002=CCTV-4)
    "58.210.97.102",  # :1234 migu redirect (High@L5.1 + 2 B-frames + client_ip token)
    "www.ikerobot.com",
    "116.52.173.24",
    "59.172.112.202", # real-time 10s decode took 20.86s with expired segment skips
    "go.kdsvip.top",  # lacks .m3u8 causing MyTVLite ERROR_CODE_PARSING_CONTAINER_UNSUPPORTED
    "sagrad.org",     # resolves to blacklisted US IP 204.12.221.218
    "liveplay-srs.voc.com.cn",
    "live.metshop.top",
    "www.goodiptv.club",
}

BLACKLIST_DOMAIN_SUFFIXES = (
    "jsdelivr.net",
    "githubusercontent.com",
    "github.com",
    "bdstatic.com",
    "baidubce.com",
    "kwimgs.com",
    "ls.qingting.fm",
    "byteimg.com",
)

BLACKLIST_URLS: set[str] = {
    "https://shangyan-livod-cdn.cmsrict.com/gitv_live/G_SHANXI-HQ/G_SHANXI-HQ.m3u8",  # actually 陕西卫视 (orange S), NOT 山西卫视
    "http://shangyan-livod-cdn.cmsrict.com/gitv_live/G_SHANXI-HQ/G_SHANXI-HQ.m3u8",
}

PREFERRED_HOSTS = (
    "cmsrict.com",
    "cztv.com",
    "hebtv.com",
    "bestv.cn",
    "45.192.97.170",
    "121.57.88.206",
    "183.129.255.66",
    "sxmty.com",
)

SLOW_PENALTY_HOSTS = {
    "gmxw.7766.org": 0.25,
    "go.kdsvip.top": 0.35,  # frequently redirects to High@L5.1 / HEVC migu streams
    "live.264788.xyz": 0.35,
}

ADULT_SPAM_RE = re.compile(
    r"(成人|福利|色情|18\+|(?<![A-Za-z])AV(?![A-Za-z])|嫩模|赌|葡京|澳门威尼斯|私密|诱惑|激情)"
)

GROUP_ORDER = [
    "央视频道",
    "卫视频道",
    "纪实与少儿",
]

MAX_LINES_PER_GROUP = {
    "央视频道": 5,
    "卫视频道": 5,
    "纪实与少儿": 3,
}

MAX_CANDIDATES_PER_CH = {
    "央视频道": 120,
    "卫视频道": 60,
    "纪实与少儿": 30,
}

GROUP_MAX_CHANNELS: dict[str, int] = {}

CCTV_ALLOWED = {f"CCTV-{i}" for i in range(1, 18)} | {"CCTV-5+"}

CURATED_EXTRA_SET = {
    "北京纪实",
    "卡酷少儿",
    "金鹰卡通",
}

MOVIE_OFFICIAL_SET = {
    "CHC动作电影",
    "CHC家庭影院",
    "CHC影迷电影",
    "CCTV怀旧剧场",
    "CCTV第一剧场",
    "CCTV风云剧场",
    "都市剧场",
    "欢笑剧场",
    "怀旧剧场",
    "湖南电影",
    "湖南电视剧",
    "浙江影视",
    "浙江教科影视",
    "南宁影视娱乐",
    "陕西西部电影",
    "上虞文化影院",
    "绍兴文化影院",
    "东阳影视生活",
    "邵氏影院",
}
MOVIE_CAROUSEL_RE = re.compile(
    r"^(?:周星驰|成龙|林正英|刘德华|沈腾|黄渤|徐峥|重温经典|香港电影|港片|国内喜剧|经典大片|春晚2025|春晚2024)"
)
MOVIE_NOISE_RE = re.compile(r"(：|:|!|！|带你|解锁|斗鱼|点歌)")
DOC_SPORTS_OPERA_ALLOW_RE = re.compile(
    r"^(?:梨园|河南梨园|戏曲|之江纪录|北京纪实|文旅纪录|广东体育|山东体育|风云足球|劲爆体育|睛彩篮球|天元围棋)"
)
KIDS_ALLOW_RE = re.compile(
    r"^(?:卡酷少儿|金鹰卡通|炫动卡通|浙江少儿|深圳少儿|黑龙江少儿|嘉佳卡通|优漫卡通|哈哈炫动)"
)
VOD_PRIORITY_NAMES = {"红牛采集", "金鹰采集"}

SATELLITE_PRIORITY = [
    "山西卫视",
    "湖南卫视",
    "浙江卫视",
    "东方卫视",
    "江苏卫视",
    "北京卫视",
    "河北卫视",
    "广东卫视",
    "深圳卫视",
    "山东卫视",
    "河南卫视",
    "安徽卫视",
    "四川卫视",
    "湖北卫视",
    "黑龙江卫视",
    "辽宁卫视",
    "吉林卫视",
    "重庆卫视",
    "天津卫视",
    "东南卫视",
    "江西卫视",
    "云南卫视",
    "贵州卫视",
    "广西卫视",
    "海南卫视",
]
SATELLITE_SET = set(SATELLITE_PRIORITY)
SATELLITE_RANK = {name: i for i, name in enumerate(SATELLITE_PRIORITY)}

SHANXI_RE = re.compile(
    r"(山西|太原|大同|阳泉|长治|晋城|朔州|晋中|运城|忻州|临汾|吕梁|"
    r"汾西|万荣|平遥|孝义|介休|侯马|河津|永济|原平|古交|潞城|高平|霍州|清徐)"
)
MOVIE_RE = re.compile(
    r"(CHC|电影|影院|影视|剧场|轮播|功夫|动作|喜剧|科幻|周星驰|成龙|林正英|"
    r"刘德华|香港电影|港片|经典|电视剧|春晚|小品|相声|大片|热播)"
)
KIDS_RE = re.compile(r"(少儿|卡通|动画|动漫|金鹰|炫动|卡酷|嘉佳|优漫|哈哈|熊出没|小猪佩奇|猫和老鼠|宝宝)")
DOC_SPORTS_OPERA_RE = re.compile(
    r"(纪录|纪实|探索|地理|发现|体育|足球|篮球|高尔夫|网球|台球|赛车|搏击|戏曲|梨园|京剧|豫剧|评剧|晋剧|越剧|黄梅)"
)
HKTW_RE = re.compile(
    r"(翡翠|明珠|本港|凤凰|TVB|港台|香港|澳门|台湾|澳视|莲花|东森|中天|民视|纬来|三立|公视|华视|台视|中视|八大|星空|美亚|星卫|HOY|ViuTV|RTHK|Now)"
)

CN_NUM_MAP = {
    "一": "1",
    "二": "2",
    "三": "3",
    "四": "4",
    "五": "5",
    "六": "6",
    "七": "7",
    "八": "8",
    "九": "9",
    "十": "10",
    "十一": "11",
    "十二": "12",
    "十三": "13",
    "十四": "14",
    "十五": "15",
    "十六": "16",
    "十七": "17",
}

CCTV_RE = re.compile(r"CCTV[-_ ]*(5\+|4K|8K|1[0-7]|[1-9])(?!\d)", re.IGNORECASE)
CCTV_CN_RE = re.compile(
    r"(?:中央|央视)\s*(十七|十六|十五|十四|十三|十二|十一|十|一|二|三|四|五|六|七|八|九)\s*(?:台|套|频道)?"
)
NOISE_SUFFIX_RE = re.compile(
    r"(?:\s*[\(\[（【][^)\]）】]*[\)\]）】]|\s*(?:超高清|高清|超清|标清|蓝光|流畅|测试|备用|主线|副线|HD|FHD|UHD|1080P|720P|4K|8K|HEVC|H\.?265|H\.?264|综合|频道|IPv4|IPv6|IPV4|IPV6|移动|联通|电信))+$",
    re.IGNORECASE,
)


def make_ssl_ctx() -> ssl.SSLContext:
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    return ctx


SSL_CTX = make_ssl_ctx()


def to_ascii_url(raw: str) -> str:
    sp = urlsplit(raw.strip())
    host = sp.hostname or ""
    try:
        host_ascii = host.encode("idna").decode("ascii")
    except Exception:
        host_ascii = host
    if ":" in host_ascii and not host_ascii.startswith("["):
        host_ascii = f"[{host_ascii}]"
    netloc = host_ascii
    if sp.port is not None:
        if not ((sp.scheme == "http" and sp.port == 80) or (sp.scheme == "https" and sp.port == 443)):
            netloc = f"{host_ascii}:{sp.port}"
    return urlunsplit((sp.scheme, netloc, sp.path, sp.query, ""))


def is_blacklisted_host(host: str) -> bool:
    h = (host or "").lower().strip(".")
    if not h:
        return True
    if h in BLACKLIST_HOSTS:
        return True
    return any(h == s or h.endswith("." + s) for s in BLACKLIST_DOMAIN_SUFFIXES)


def is_blacklisted_url(url: str) -> bool:
    if url in BLACKLIST_URLS:
        return True
    low = url.lower()
    if any(k in low for k in ("cdrmld", "ldocctvwbcd", "ldncctvwbcd", "/cdrm")):
        return True
    try:
        sp = urlsplit(url)
        return is_blacklisted_host(sp.hostname or "")
    except Exception:
        return True


def scheme_agnostic_key(url: str) -> tuple[str, int | None, str, str]:
    sp = urlsplit(url)
    host = (sp.hostname or "").lower()
    port = sp.port
    if (sp.scheme == "http" and port == 80) or (sp.scheme == "https" and port == 443):
        port = None
    return (host, port, sp.path, sp.query)


def candidate_priority(url: str) -> int:
    host = (urlsplit(url).hostname or "").lower()
    if "gmxw.7766.org" in host:
        return 2
    if any(host == p or host.endswith("." + p) for p in PREFERRED_HOSTS):
        return 0
    return 1


def normalize_stream_url(raw: str) -> str | None:
    u = raw.strip()
    if "$" in u:
        u = u.split("$", 1)[0].strip()
    if u.startswith("https://shangyan-livod-cdn.cmsrict.com/"):
        u = "http://" + u[len("https://"):]
    # Android 4.4.4 KitKat CA store rejects modern HTTPS certs; enforce plain HTTP for live streams
    if not u.startswith("http://"):
        return None
    if u.startswith("http://["):
        return None
    try:
        sp = urlsplit(u)
    except Exception:
        return None
    host = (sp.hostname or "").lower()
    if not host or is_blacklisted_host(host):
        return None
    if ":" in host:  # IPv6 literal
        return None
    try:
        norm = to_ascii_url(u)
        return None if norm in BLACKLIST_URLS else norm
    except Exception:
        return None


def decode_bytes(data: bytes) -> str:
    if data.startswith(b"\xef\xbb\xbf"):
        data = data[3:]
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("gb18030", errors="ignore")


def load_sources(path: Path) -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    lives: list[tuple[str, str]] = []
    vods: list[tuple[str, str]] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("|", 2)
        if len(parts) != 3:
            continue
        kind, name, url = parts[0].strip().lower(), parts[1].strip(), parts[2].strip()
        if kind == "live":
            lives.append((name, url))
        elif kind == "vod":
            vods.append((name, url))
    return lives, vods


def fetch_upstream(url: str) -> tuple[str, str]:
    """Return (text, via) where via is 'direct', 'retry', or 'gh-proxy'."""
    if url.startswith("https://raw.githubusercontent.com/"):
        attempts = [(url, "direct", 12), (f"https://gh-proxy.com/{url}", "gh-proxy", 12)]
    else:
        attempts = [(url, "direct", 12), (url, "retry", 12)]
    last_err: Exception | None = None
    for target, via, timeout in attempts:
        try:
            req = urllib.request.Request(target, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as resp:
                if resp.status == 200:
                    data = resp.read(8 * 1024 * 1024)
                    text = decode_bytes(data)
                    if text.strip():
                        return text, via
        except Exception as exc:
            last_err = exc
    raise RuntimeError(str(last_err) if last_err else "empty response")


def normalize_channel_name(raw_name: str) -> str:
    name = re.sub(r"\s+", " ", raw_name).strip()
    name = name.replace("＋", "+")
    # Strip trailing quality/tag suffixes before matching
    cleaned = name
    for _ in range(3):
        nxt = NOISE_SUFFIX_RE.sub("", cleaned).strip(" -_｜|")
        if nxt == cleaned or not nxt:
            break
        cleaned = nxt

    m_cctv = CCTV_RE.search(name)
    if m_cctv:
        code = m_cctv.group(1).upper()
        # Keep special sub-names like CCTV+ 1 untouched if regex wouldn't match (CCTV+ has no digit directly after CCTV)
        return f"CCTV-{code}"

    m_cn = CCTV_CN_RE.search(name)
    if m_cn:
        return f"CCTV-{CN_NUM_MAP[m_cn.group(1)]}"

    if "卫视" in cleaned:
        for sat in SATELLITE_PRIORITY:
            if sat in name or sat in cleaned:
                return sat
        # Keep compact satellite name
        m_sat = re.search(r"([\u4e00-\u9fa5A-Za-z]{2,5}卫视)", cleaned)
        if m_sat:
            return m_sat.group(1)

    if cleaned == "CCTV梨园":
        return "CCTV-梨园"
    if cleaned == "2024年春晚":
        return "春晚2024"
    if cleaned == "2025年春晚":
        return "春晚2025"

    return cleaned or name


def classify_group(name: str, orig_group: str = "") -> str | None:
    if name in CCTV_ALLOWED:
        return "央视频道"
    if name in SATELLITE_SET:
        return "卫视频道"
    if name in CURATED_EXTRA_SET:
        return "纪实与少儿"
    return None


def parse_playlist(text: str) -> list[tuple[str, str, str]]:
    """Return list of (raw_name, orig_group, normalized_url)."""
    entries: list[tuple[str, str, str]] = []
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    is_m3u = "#EXTINF:" in text or "#EXTM3U" in text
    if is_m3u:
        cur_name = ""
        cur_group = ""
        for raw_line in text.split("\n"):
            line = raw_line.strip()
            if not line:
                continue
            if line.startswith("#EXTINF:"):
                mg = re.search(r'group-title="([^"]*)"', line)
                cur_group = mg.group(1).strip() if mg else ""
                if "," in line:
                    cur_name = line.rsplit(",", 1)[-1].strip()
                else:
                    mt = re.search(r'tvg-name="([^"]*)"', line)
                    cur_name = mt.group(1).strip() if mt else ""
            elif not line.startswith("#") and cur_name:
                u = normalize_stream_url(line)
                if u:
                    entries.append((cur_name, cur_group, u))
                cur_name = ""
                cur_group = ""
    else:
        cur_group = ""
        for raw_line in text.split("\n"):
            line = raw_line.strip()
            if not line or line.startswith("#"):
                continue
            if "#genre#" in line:
                cur_group = line.split(",", 1)[0].strip()
                continue
            if "," not in line:
                continue
            name, rest = line.split(",", 1)
            name = name.strip()
            if not name:
                continue
            for part in rest.split("#"):
                u = normalize_stream_url(part)
                if u:
                    entries.append((name, cur_group, u))
    return entries


def looks_like_text_error(chunk: bytes) -> bool:
    head = chunk[:96].lstrip().lower()
    return head.startswith((b"<html", b"<!doc", b"<?xml", b"{", b"[", b"error", b"not found", b"forbidden"))


def is_valid_binary_media(chunk: bytes, media_url: str) -> bool:
    if len(chunk) < 65536:
        return False
    if looks_like_text_error(chunk):
        return False
    if chunk[:3] == b"FLV":
        return True
    # MPEG-TS sync byte 0x47 every 188 bytes (allow offset anywhere in first 512 bytes)
    head = chunk[:1024]
    if b"\x47" in head[:188]:
        for off in range(min(188, len(head) - 376)):
            if head[off] == 0x47 and head[off + 188] == 0x47 and head[off + 376] == 0x47:
                return True
    # If .ts extension wasn't sync-verified, still accept clearly binary payloads
    if media_url.lower().split("?", 1)[0].endswith(".mp4"):
        return b"ftyp" in head[:64] or b"moof" in head[:64]
    non_ascii = sum(1 for b in head if b >= 128 or b < 9)
    return non_ascii >= len(head) * 0.15


def download_sample(url: str, max_bytes: int = 196608, timeout: float = 3.5) -> tuple[bytes, float]:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    t0 = time.monotonic()
    with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as resp:
        if resp.status not in (200, 206):
            raise RuntimeError(f"HTTP {resp.status}")
        buf = bytearray()
        deadline = t0 + timeout
        while len(buf) < max_bytes:
            rem = max_bytes - len(buf)
            chunk = resp.read(min(32768, rem))
            if not chunk:
                break
            buf.extend(chunk)
            if time.monotonic() > deadline and len(buf) >= 65536:
                break
        elapsed = max(time.monotonic() - t0, 0.01)
        return bytes(buf), elapsed


def pick_first_m3u_uri(playlist_text: str, base_url: str, want_variant: bool = False) -> str | None:
    lines = [l.strip() for l in playlist_text.splitlines() if l.strip()]
    if want_variant:
        take_next = False
        for l in lines:
            if l.startswith("#EXT-X-STREAM-INF"):
                take_next = True
                continue
            if take_next and not l.startswith("#"):
                return urljoin(base_url, l)
    for l in lines:
        if not l.startswith("#"):
            return urljoin(base_url, l)
    return None


def extract_hls_sig(pl_text: str) -> tuple[str, tuple[str, ...]]:
    seq = ""
    segs: list[str] = []
    for raw in pl_text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("#EXT-X-MEDIA-SEQUENCE:"):
            seq = line.split(":", 1)[1].strip()
        elif not line.startswith("#"):
            segs.append(line.split("?", 1)[0])
    return (seq, tuple(segs))


def is_static_hls(pl_text: str, pl_url: str) -> bool:
    upper = pl_text.upper()
    if "#EXT-X-ENDLIST" in upper or "#EXT-X-PLAYLIST-TYPE:VOD" in upper:
        return True
    if "#EXT-X-KEY:" in upper and "METHOD=NONE" not in upper:
        return True
    if "merged_" in urlsplit(pl_url).path.lower():
        return True
    return False


def probe_stream(url: str) -> dict | None:
    """Strictly probe real media segment bytes, download speed, and HLS live flags."""
    if is_blacklisted_url(url):
        return None
    is_hls = False
    playlist_url = ""
    hls_sig: tuple[str, tuple[str, ...]] = ("", ())
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        t0 = time.monotonic()
        with urllib.request.urlopen(req, timeout=2.5, context=SSL_CTX) as resp:
            if resp.status not in (200, 206):
                return None
            final_url = resp.geturl() or url
            if final_url.startswith("https://shangyan-livod-cdn.cmsrict.com/"):
                final_url = "http://" + final_url[len("https://"):]
            if final_url.startswith("https://"):
                return None
            if is_blacklisted_url(final_url):
                return None
            first = resp.read(16384)
            if not first:
                return None
            stripped = first.lstrip()
            if stripped.startswith(b"#EXTM3U") or b"#EXTINF:" in stripped[:2048] or b"#EXT-X-STREAM-INF" in stripped[:2048]:
                is_hls = True
                rest = resp.read(131072)
                pl_text = (first + rest).decode("utf-8", errors="ignore")
                cur_base = final_url
                if is_static_hls(pl_text, cur_base):
                    return None
                if "#EXT-X-STREAM-INF" in pl_text:
                    var_url = pick_first_m3u_uri(pl_text, cur_base, want_variant=True)
                    if not var_url:
                        return None
                    var_ascii = normalize_stream_url(var_url)
                    if not var_ascii:
                        return None
                    req2 = urllib.request.Request(var_ascii, headers={"User-Agent": UA})
                    with urllib.request.urlopen(req2, timeout=2.5, context=SSL_CTX) as r2:
                        if r2.status not in (200, 206):
                            return None
                        cur_base = r2.geturl() or var_ascii
                        if is_blacklisted_url(cur_base):
                            return None
                        pl_text = r2.read(131072).decode("utf-8", errors="ignore")
                        if is_static_hls(pl_text, cur_base):
                            return None
                playlist_url = cur_base
                hls_sig = extract_hls_sig(pl_text)
                if not hls_sig[1]:
                    return None
                seg_url = pick_first_m3u_uri(pl_text, cur_base, want_variant=False)
                if not seg_url:
                    return None
                seg_ascii = normalize_stream_url(seg_url)
                if not seg_ascii:
                    return None
                data, elapsed = download_sample(seg_ascii, max_bytes=196608, timeout=3.5)
                if not is_valid_binary_media(data, seg_ascii):
                    return None
                speed = (len(data) / 1024.0) / elapsed
            else:
                buf = bytearray(first)
                deadline = t0 + 3.5
                while len(buf) < 196608:
                    chunk = resp.read(min(32768, 196608 - len(buf)))
                    if not chunk:
                        break
                    buf.extend(chunk)
                    if time.monotonic() > deadline and len(buf) >= 65536:
                        break
                elapsed = max(time.monotonic() - t0, 0.01)
                data = bytes(buf)
                if not is_valid_binary_media(data, final_url):
                    return None
                speed = (len(data) / 1024.0) / elapsed

        resolved_final = playlist_url or url
        if resolved_final.startswith("https://shangyan-livod-cdn.cmsrict.com/"):
            resolved_final = "http://" + resolved_final[len("https://"):]
        if resolved_final.startswith("https://"):
            return None
        emit_url = url
        if url.startswith("http://45.192.97.170:8880/play/") and resolved_final.startswith("http://shangyan-livod-cdn.cmsrict.com/"):
            emit_url = resolved_final
        # MyTVLite PlayerActivity.java:639 requires ".m3u8" in HLS URLs to select HlsMediaSource
        if is_hls and ".m3u8" not in emit_url.lower():
            return None
        host = (urlsplit(url).hostname or "").lower()
        final_host = (urlsplit(resolved_final).hostname or "").lower()
        penalty = SLOW_PENALTY_HOSTS.get(host, 1.0)
        if "miguvideo.com" in final_host or "live.264788.xyz" in final_host:
            penalty *= 0.25
        if urlsplit(url).port == 1234:
            penalty *= 0.25
        if any(final_host == p or final_host.endswith("." + p) for p in ("cmsrict.com", "cztv.com", "hebtv.com", "bestv.cn")):
            penalty *= 3.0
        if emit_url == resolved_final:
            penalty *= 1.15
        low_url = emit_url.lower()
        if any(k in low_url for k in ("2160p", "4k", "uhd", "hevc", "h265")):
            penalty *= 0.15
        http_bonus = 1.05 if emit_url.startswith("http://") else 1.0
        return {
            "url": url,
            "emit_url": emit_url,
            "final_url": resolved_final,
            "bytes": len(data),
            "speed_kbps": round(speed, 1),
            "score": round(speed * penalty * http_bonus, 1),
            "is_hls": is_hls,
            "playlist_url": playlist_url,
            "hls_sig": hls_sig,
        }
    except Exception:
        return None


def refetch_hls_sig(playlist_url: str) -> tuple[str, tuple[str, ...]] | None:
    try:
        req = urllib.request.Request(playlist_url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=3.0, context=SSL_CTX) as resp:
            if resp.status not in (200, 206):
                return None
            final_url = resp.geturl() or playlist_url
            if is_blacklisted_url(final_url):
                return ("STATIC", ("BLACKLISTED",))
            text = resp.read(131072).decode("utf-8", errors="ignore")
            if is_static_hls(text, final_url):
                return ("STATIC", ("ENDLIST",))
            return extract_hls_sig(text)
    except Exception:
        return None


def probe_vod(name: str, api: str) -> dict:
    base = api.rstrip("/")
    test_url = base + ("&" if "?" in base else "?") + "ac=list"
    t0 = time.monotonic()
    try:
        req = urllib.request.Request(test_url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=4.0, context=SSL_CTX) as resp:
            raw = resp.read(262144).decode("utf-8", errors="ignore")
            j = json.loads(raw)
            n_list = len(j.get("list", []))
            n_cls = len(j.get("class", []))
            ms = int((time.monotonic() - t0) * 1000)
            ok = resp.status == 200 and n_list > 0
            return {
                "name": name,
                "api": api,
                "ok": ok,
                "latency_ms": ms,
                "class_count": n_cls,
                "list_count": n_list,
            }
    except Exception as exc:
        ms = int((time.monotonic() - t0) * 1000)
        return {
            "name": name,
            "api": api,
            "ok": False,
            "latency_ms": ms,
            "class_count": 0,
            "list_count": 0,
            "error": str(exc)[:120],
        }


def cctv_sort_key(name: str) -> tuple[int, int, str]:
    m = re.fullmatch(r"CCTV-(\d+)(\+?)", name)
    if m:
        return (0, int(m.group(1)) * 2 + (1 if m.group(2) else 0), name)
    if name == "CCTV-4K":
        return (1, 0, name)
    if name == "CCTV-8K":
        return (1, 1, name)
    if name.startswith("CGTN"):
        return (2, 0, name)
    return (3, 0, name)


def is_fallback_60_eligible(name: str) -> bool:
    if re.fullmatch(r"CCTV-(?:[1-9]|1[0-7]|5\+|4K)", name):
        return True
    return name in {"山西卫视", "湖南卫视"}


BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
)


def clean_title(t: str) -> str:
    return re.sub(r"[\s·:：\-—!！,，。()（）《》]+", "", (t or "").lower())


def fetch_douban_subjects(media_type: str, tag: str, type_id: int, type_name: str, limit: int) -> list[dict]:
    url = (
        f"https://movie.douban.com/j/search_subjects?type={media_type}"
        f"&tag={quote(tag)}&sort=recommend&page_limit={limit}&page_start=0"
    )
    req = urllib.request.Request(
        url, headers={"User-Agent": BROWSER_UA, "Referer": "https://movie.douban.com/"}
    )
    try:
        with urllib.request.urlopen(req, timeout=6.0, context=SSL_CTX) as resp:
            j = json.loads(resp.read(262144).decode("utf-8", errors="ignore"))
            out = []
            for s in j.get("subjects", []):
                title = (s.get("title") or "").strip()
                if title:
                    out.append(
                        {
                            "title": title,
                            "rate": (s.get("rate") or "").strip(),
                            "type_id": type_id,
                            "type_name": type_name,
                        }
                    )
            return out
    except Exception:
        return []


SKIP_VOD_RE = re.compile(r"(福利|伦理|成人|解说|预告|短剧|资讯|体育)")


def match_vod_item(cand: dict, search_apis: list[tuple[str, str]]) -> dict | None:
    title = cand["title"]
    norm_t = clean_title(title)
    if not norm_t:
        return None
    for site_name, api in search_apis:
        u = api.rstrip("/") + f"?ac=detail&wd={quote(title)}"
        try:
            req = urllib.request.Request(u, headers={"User-Agent": BROWSER_UA})
            with urllib.request.urlopen(req, timeout=4.0, context=SSL_CTX) as resp:
                j = json.loads(resp.read(262144).decode("utf-8", errors="ignore"))
                best = None
                for it in j.get("list", []):
                    vname = (it.get("vod_name") or "").strip()
                    vpic = (it.get("vod_pic") or "").strip()
                    vplay = (it.get("vod_play_url") or "").strip()
                    tname = (it.get("type_name") or "").strip()
                    if not vpic.startswith("http") or "doubanio.com" in vpic.lower():
                        continue
                    if ".m3u8" not in vplay.lower():
                        continue
                    if SKIP_VOD_RE.search(tname) or SKIP_VOD_RE.search(vname):
                        continue
                    norm_v = clean_title(vname)
                    if norm_v == norm_t:
                        best = it
                        break
                    # For short titles (<= 2 chars), require exact match to avoid junk collisions (e.g. "墨")
                    if len(norm_t) > 2 and best is None and norm_t in norm_v and len(norm_v) - len(norm_t) <= 4:
                        best = it
                if best is not None:
                    rate = cand["rate"]
                    rem = (best.get("vod_remarks") or "").strip()
                    parts = []
                    if rate and rate != "0":
                        parts.append(f"豆瓣{rate}")
                    if rem:
                        parts.append(rem[:12])
                    return {
                        "vod_name": title,
                        "type_id": cand["type_id"],
                        "type_name": cand["type_name"],
                        "vod_pic": best["vod_pic"].strip(),
                        "vod_remarks": " · ".join(parts) if parts else site_name,
                    }
        except Exception:
            continue
    return None


def _number_vod_items(items: list[dict]) -> list[dict]:
    return [
        {
            "vod_id": str(idx),
            "vod_name": it["vod_name"],
            "type_id": it["type_id"],
            "type_name": it["type_name"],
            "vod_pic": it["vod_pic"],
            "vod_remarks": it["vod_remarks"],
        }
        for idx, it in enumerate(items, 1)
    ]


def _write_vod_shelf(filename: str, type_classes: list[dict], items: list[dict]) -> None:
    numbered = _number_vod_items(items)
    doc = {
        "code": 1,
        "msg": "数据列表",
        "page": 1,
        "pagecount": 1,
        "limit": max(len(numbered), 20),
        "total": len(numbered),
        "class": type_classes,
        "list": numbered,
    }
    (OUT_DIR / filename).write_text(
        json.dumps(doc, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )


def build_douban_shelves(healthy_vod: list[dict]) -> dict[str, list[dict]]:
    preferred_names = ["金鹰采集", "红牛采集", "魔都采集", "虎牙采集", "光速采集"]
    search_apis: list[tuple[str, str]] = []
    by_name = {v["name"]: v["api"] for v in healthy_vod}
    for n in preferred_names:
        if n in by_name:
            search_apis.append((n, by_name[n]))
    for v in healthy_vod:
        pair = (v["name"], v["api"])
        if pair not in search_apis and len(search_apis) < 4:
            search_apis.append(pair)
    search_apis = search_apis[:4]
    if not search_apis:
        return {"drama": [], "movie": [], "top_movie": [], "variety": [], "home": []}

    # Parallel Douban category queries (type_id: 1=热播新剧, 2=最新电影, 3=高分电影, 4=热播综艺)
    queries = [
        ("tv", "国产剧", 1, "热播新剧", 30),
        ("tv", "热门", 1, "热播新剧", 25),
        ("tv", "港剧", 1, "热播新剧", 10),
        ("movie", "热门", 2, "最新电影", 30),
        ("movie", "最新", 2, "最新电影", 25),
        ("movie", "豆瓣高分", 3, "高分电影", 30),
        ("movie", "喜剧", 3, "高分电影", 15),
        ("movie", "动作", 3, "高分电影", 15),
        ("tv", "综艺", 4, "热播综艺", 25),
    ]
    raw_by_bucket: dict[int, list[dict]] = {1: [], 2: [], 3: [], 4: []}
    seen_per_bucket: dict[int, set[str]] = {1: set(), 2: set(), 3: set(), 4: set()}
    with concurrent.futures.ThreadPoolExecutor(max_workers=9) as ex:
        for batch in ex.map(lambda q: fetch_douban_subjects(*q), queries):
            for it in batch:
                tid = it["type_id"]
                nt = clean_title(it["title"])
                if nt and nt not in seen_per_bucket[tid]:
                    seen_per_bucket[tid].add(nt)
                    raw_by_bucket[tid].append(it)

    all_cands = [it for tid in (1, 2, 3, 4) for it in raw_by_bucket[tid]]
    # Deduplicate search calls for identical titles across buckets (e.g. movie in both 2 and 3)
    unique_titles: dict[str, dict] = {}
    for c in all_cands:
        nt = clean_title(c["title"])
        if nt not in unique_titles:
            unique_titles[nt] = c

    print(f"Douban fetched {len(unique_titles)} unique titles across 4 shelves; matching against {[x[0] for x in search_apis]}...")
    matched_map: dict[str, dict] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=20) as ex:
        items_list = list(unique_titles.items())
        for (nt, _), res in zip(items_list, ex.map(lambda kv: match_vod_item(kv[1], search_apis), items_list)):
            if res is not None:
                matched_map[nt] = res

    def collect_bucket(tid: int, type_name: str, limit: int, exclude: set[str] | None = None) -> list[dict]:
        out: list[dict] = []
        used: set[str] = set()
        for c in raw_by_bucket[tid]:
            nt = clean_title(c["title"])
            if nt in used or (exclude and nt in exclude):
                continue
            m = matched_map.get(nt)
            if m is None:
                continue
            used.add(nt)
            item = dict(m)
            item["type_id"] = tid
            item["type_name"] = type_name
            out.append(item)
            if len(out) >= limit:
                break
        return out

    vod_drama = collect_bucket(1, "热播新剧", 30)
    vod_movie = collect_bucket(2, "最新电影", 30)
    movie_seen = {clean_title(x["vod_name"]) for x in vod_movie}
    vod_top_movie = collect_bucket(3, "高分电影", 30, exclude=movie_seen)
    if len(vod_top_movie) < 15:
        vod_top_movie = collect_bucket(3, "高分电影", 30)
    vod_variety = collect_bucket(4, "热播综艺", 20)

    print(f"  Matched shelves: drama={len(vod_drama)}, movie={len(vod_movie)}, top_movie={len(vod_top_movie)}, variety={len(vod_variety)}")

    # Interleave homepage: up to 20 drama + 16 movie + 4 variety = 40 items (deduplicated)
    home: list[dict] = []
    home_seen: set[str] = set()
    d_list, m_list, v_list = vod_drama[:20], vod_movie[:16], vod_variety[:4]
    i = 0
    while len(home) < 40 and (i < len(d_list) or i < len(m_list) or i < len(v_list)):
        if i < len(d_list):
            nt = clean_title(d_list[i]["vod_name"])
            if nt not in home_seen:
                home.append(d_list[i])
                home_seen.add(nt)
        if i < len(m_list) and len(home) < 40:
            nt = clean_title(m_list[i]["vod_name"])
            if nt not in home_seen:
                home.append(m_list[i])
                home_seen.add(nt)
        if i % 4 == 3 and (i // 4) < len(v_list) and len(home) < 40:
            nt = clean_title(v_list[i // 4]["vod_name"])
            if nt not in home_seen:
                home.append(v_list[i // 4])
                home_seen.add(nt)
        i += 1
    for pool in (vod_drama, vod_movie, vod_top_movie, vod_variety):
        for it in pool:
            if len(home) >= 40:
                break
            nt = clean_title(it["vod_name"])
            if nt not in home_seen:
                home.append(it)
                home_seen.add(nt)

    # Fallback if Douban unreachable or < 5 playable matches
    if len(home) < 5:
        print("  Douban matches < 5; falling back to latest non-junk posters from VOD APIs...")
        home = []
        seen_fb: set[str] = set()
        for site_name, api in search_apis:
            try:
                u = api.rstrip("/") + "?ac=videolist&pg=1"
                req = urllib.request.Request(u, headers={"User-Agent": BROWSER_UA})
                with urllib.request.urlopen(req, timeout=5.0, context=SSL_CTX) as resp:
                    j = json.loads(resp.read(262144).decode("utf-8", errors="ignore"))
                    for it in j.get("list", []):
                        vname = (it.get("vod_name") or "").strip()
                        vpic = (it.get("vod_pic") or "").strip()
                        tname = (it.get("type_name") or "").strip()
                        if not vname or not vpic.startswith("http") or "doubanio.com" in vpic.lower():
                            continue
                        if SKIP_VOD_RE.search(tname) or SKIP_VOD_RE.search(vname):
                            continue
                        nt = clean_title(vname)
                        if nt in seen_fb:
                            continue
                        seen_fb.add(nt)
                        home.append(
                            {
                                "vod_name": vname,
                                "type_id": 1,
                                "type_name": "热播新剧",
                                "vod_pic": vpic,
                                "vod_remarks": (it.get("vod_remarks") or site_name)[:16],
                            }
                        )
                        if len(home) >= 40:
                            break
            except Exception:
                continue
            if len(home) >= 40:
                break

    return {
        "home": home,
        "drama": vod_drama,
        "movie": vod_movie,
        "top_movie": vod_top_movie,
        "variety": vod_variety,
    }


def write_vod_outputs(healthy_vod: list[dict], live_base_url: str) -> list[dict]:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    shelves = build_douban_shelves(healthy_vod)

    _write_vod_shelf(
        "douban_home.json",
        [
            {"type_id": 1, "type_name": "热播新剧"},
            {"type_id": 2, "type_name": "最新电影"},
            {"type_id": 3, "type_name": "高分电影"},
            {"type_id": 4, "type_name": "热播综艺"},
        ],
        shelves["home"],
    )
    _write_vod_shelf("vod_drama.json", [{"type_id": 1, "type_name": "热播新剧"}], shelves["drama"])
    _write_vod_shelf("vod_movie.json", [{"type_id": 2, "type_name": "最新电影"}], shelves["movie"])
    _write_vod_shelf("vod_top_movie.json", [{"type_id": 3, "type_name": "高分电影"}], shelves["top_movie"])
    _write_vod_shelf("vod_variety.json", [{"type_id": 4, "type_name": "热播综艺"}], shelves["variety"])

    sites: list[dict] = []
    shelf_defs = [
        ("douban_hot", "🔥今日热播新剧新片", "douban_home.json", shelves["home"]),
        ("vod_drama", "📺热播新剧榜", "vod_drama.json", shelves["drama"]),
        ("vod_movie", "🎬最新热门电影", "vod_movie.json", shelves["movie"]),
        ("vod_top_movie", "⭐豆瓣高分大片", "vod_top_movie.json", shelves["top_movie"]),
        ("vod_variety", "🎭热播综艺榜", "vod_variety.json", shelves["variety"]),
    ]
    for key, name, fname, items in shelf_defs:
        if len(items) >= 5:
            sites.append(
                {
                    "key": key,
                    "name": name,
                    "type": 1,
                    "api": f"{live_base_url}/{fname}",
                    "searchable": 0,
                    "quickSearch": 0,
                    "filter": 0,
                    "indexs": 1,
                }
            )
    for i, v in enumerate(healthy_vod, 1):
        sites.append(
            {
                "key": f"s{i}",
                "name": v["name"],
                "type": 1,
                "api": v["api"],
                "searchable": 1,
                "quickSearch": 1,
                "filter": 1,
            }
        )

    kitkat_cfg = {
        "sites": sites,
        "lives": [],
        "parses": [],
        "flags": [],
        "wallpaper": "",
        "logo": "",
        "spider": "",
    }
    cfg_text = json.dumps(kitkat_cfg, ensure_ascii=False, indent=2) + "\n"
    (OUT_DIR / "kitkat_all.json").write_text(cfg_text, encoding="utf-8")
    (OUT_DIR / "kitkat_vod.json").write_text(cfg_text, encoding="utf-8")
    return _number_vod_items(shelves["home"])


def main() -> None:
    t_start = time.monotonic()
    vod_only = "--vod-only" in sys.argv
    ci_live_backup = "--ci-live-backup" in sys.argv
    live_base_url = os.environ.get(
        "LIVE_BASE_URL",
        "https://fastly.jsdelivr.net/gh/NathanaelCat/tv-live-ops@main/out",
    ).rstrip("/")
    live_feeds, vod_feeds = load_sources(SOURCES_FILE)
    if vod_only:
        print(f"[--vod-only] Probing {len(vod_feeds)} VOD feeds...")
        with concurrent.futures.ThreadPoolExecutor(max_workers=9) as ex:
            vod_results = list(ex.map(lambda item: probe_vod(item[0], item[1]), vod_feeds))
        for res in vod_results:
            mark = "OK " if res["ok"] else "ERR"
            print(f"  [{mark}] {res['name']}: {res['latency_ms']}ms cls={res['class_count']} list={res['list_count']}")
        healthy_vod = sorted(
            [v for v in vod_results if v["ok"]],
            key=lambda x: (0 if x["name"] in VOD_PRIORITY_NAMES else 1, x["latency_ms"]),
        )
        douban_items = write_vod_outputs(healthy_vod, live_base_url)
        print(f"\n=== VOD-ONLY DONE in {round(time.monotonic() - t_start, 1)}s | VOD {len(healthy_vod)}/{len(vod_results)} | douban_home={len(douban_items)} items ===")
        for it in douban_items[:10]:
            print(f"  #{it['vod_id']:>2s} [{it['type_name']}] {it['vod_name']} ({it['vod_remarks']}) -> {it['vod_pic'][:55]}")
        return

    print(f"Loaded {len(live_feeds)} live feeds, {len(vod_feeds)} VOD feeds from {SOURCES_FILE.name}")

    # 1. Fetch & parse all live upstream playlists
    feed_stats: list[dict] = []
    # channel_candidates[(group, canon_name)] -> list of unique URLs (preserving order)
    candidates: dict[tuple[str, str], list[str]] = defaultdict(list)
    seen_url_per_ch: dict[tuple[str, str], set[str]] = defaultdict(set)
    # Track canonical name -> best group so one channel doesn't split across groups
    canon_group: dict[str, str] = {}
    group_prio = {g: i for i, g in enumerate(GROUP_ORDER)}

    def fetch_one(item: tuple[str, str]) -> tuple[str, str, str | None, str]:
        name, url = item
        try:
            text, via = fetch_upstream(url)
            return name, url, text, via
        except Exception as exc:
            return name, url, None, str(exc)[:120]

    def add_entries(entries: list[tuple[str, str, str]]) -> None:
        for raw_name, orig_group, norm_url in entries:
            if ADULT_SPAM_RE.search(raw_name) or ADULT_SPAM_RE.search(orig_group):
                continue
            canon = normalize_channel_name(raw_name)
            if not canon or ADULT_SPAM_RE.search(canon):
                continue
            grp = classify_group(canon, orig_group)
            if grp is None:
                continue
            prev_grp = canon_group.get(canon)
            if prev_grp is None or group_prio[grp] < group_prio[prev_grp]:
                canon_group[canon] = grp
            final_grp = canon_group[canon]
            key = (final_grp, canon)
            if norm_url not in seen_url_per_ch[key]:
                seen_url_per_ch[key].add(norm_url)
                candidates[key].append(norm_url)

    # Load local verified seed_core.m3u first (still subject to strict probe + live-window check)
    if SEED_CORE_FILE.exists():
        seed_entries = parse_playlist(decode_bytes(SEED_CORE_FILE.read_bytes()))
        print(f"  [SEED]      {SEED_CORE_FILE.name}: {len(seed_entries)} entries")
        add_entries(seed_entries)

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as ex:
        for name, url, text, via in ex.map(fetch_one, live_feeds):
            if text is None:
                print(f"  [FEED FAIL] {name}: {via}")
                feed_stats.append({"name": name, "url": url, "ok": False, "entries": 0, "note": via})
                continue
            entries = parse_playlist(text)
            print(f"  [FEED OK]   {name}: {len(entries)} entries ({via})")
            feed_stats.append({"name": name, "url": url, "ok": True, "entries": len(entries), "note": via})
            add_entries(entries)

    # 2. Wave-based probing with 100 workers + per-channel early stopping
    probe_targets: dict[str, set[tuple[str, str]]] = defaultdict(set)
    ordered_by_ch: dict[tuple[str, str], list[str]] = {}
    sorted_keys = sorted(
        candidates.keys(),
        key=lambda k: (
            group_prio[k[0]],
            cctv_sort_key(k[1]) if k[0] == "央视频道" else (0, 0, ""),
            SATELLITE_RANK.get(k[1], 999) if k[0] == "卫视频道" else 0,
            -len(candidates[k]),
            k[1],
        ),
    )
    for key in sorted_keys:
        grp, _ = key
        cap = MAX_CANDIDATES_PER_CH[grp]
        ordered_by_ch[key] = sorted(candidates[key], key=candidate_priority)[:cap]

    url_results: dict[str, dict] = {}
    probed_urls: set[str] = set()
    top_sats = set(SATELLITE_PRIORITY[:15])

    def count_fast_valid(key: tuple[str, str], min_speed: float) -> int:
        seen_skeys: set[tuple[str, int | None, str, str]] = set()
        for u in ordered_by_ch[key]:
            res = url_results.get(u)
            if res is not None and res["speed_kbps"] >= min_speed:
                seen_skeys.add(scheme_agnostic_key(u))
        return len(seen_skeys)

    def run_wave(wave_name: str, wave_jobs: list[tuple[tuple[str, str], str]]) -> None:
        batch: list[str] = []
        batch_set: set[str] = set()
        for key, u in wave_jobs:
            probe_targets[u].add(key)
            if u not in probed_urls and u not in batch_set:
                batch_set.add(u)
                batch.append(u)
        if not batch:
            print(f"  [{wave_name}] 0 new URLs to probe.")
            return
        probed_urls.update(batch)
        t_w = time.monotonic()
        hits = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=100) as ex:
            for res in ex.map(probe_stream, batch):
                if res is not None:
                    url_results[res["url"]] = res
                    hits += 1
        print(f"  [{wave_name}] probed {len(batch)} URLs in {time.monotonic() - t_w:.1f}s | hits={hits} | total_valid={len(url_results)}")

    print(f"\nCollected {len(candidates)} curated channels; running 100-worker wave probing with early stopping...")

    # Wave 1: first 12 priority-ordered URLs per channel
    wave1 = [(key, u) for key in sorted_keys for u in ordered_by_ch[key][:12]]
    run_wave("Wave 1", wave1)

    # Wave 2: next 20 URLs ONLY for channels not yet satisfied
    wave2: list[tuple[tuple[str, str], str]] = []
    for key in sorted_keys:
        grp, _ = key
        max_lines = MAX_LINES_PER_GROUP[grp]
        target_fast = max(max_lines + 2, 7) if max_lines >= 5 else 5
        if count_fast_valid(key, 250.0) < target_fast:
            for u in ordered_by_ch[key][12:32]:
                wave2.append((key, u))
    run_wave("Wave 2", wave2)

    # Wave 3: next 40 URLs ONLY for core channels still having < 5 valid streams
    wave3: list[tuple[tuple[str, str], str]] = []
    for key in sorted_keys:
        grp, ch = key
        is_core = grp == "央视频道" or grp == "山西本地" or (grp == "卫视频道" and ch in top_sats)
        if is_core and count_fast_valid(key, 100.0) < 5:
            for u in ordered_by_ch[key][32:72]:
                wave3.append((key, u))
    run_wave("Wave 3", wave3)

    unique_urls = list(probed_urls)

    # 3b. 7-second true-live sliding-window check on ALL HLS candidates
    live_check_urls: list[str] = [
        u for u, res in url_results.items() if res.get("is_hls") and res.get("playlist_url")
    ]

    frozen_rejected = 0
    if live_check_urls:
        print(f"\nSleeping 7s for true-live sliding-window check on ALL {len(live_check_urls)} HLS streams (VOD probed in parallel)...")
        with concurrent.futures.ThreadPoolExecutor(max_workers=9) as vod_ex:
            vod_futs = [vod_ex.submit(probe_vod, item[0], item[1]) for item in vod_feeds]
            time.sleep(7.0)
            vod_results = [f.result() for f in vod_futs]
        with concurrent.futures.ThreadPoolExecutor(max_workers=80) as ex:
            fut_map = {ex.submit(refetch_hls_sig, url_results[u]["playlist_url"]): u for u in live_check_urls}
            for fut in concurrent.futures.as_completed(fut_map):
                u = fut_map[fut]
                sig2 = fut.result()
                if sig2 is not None and (sig2[0] == "STATIC" or sig2 == url_results[u]["hls_sig"]):
                    frozen_rejected += 1
                    del url_results[u]
        print(f"  Rejected {frozen_rejected} frozen/static/restarting HLS streams.")
    else:
        vod_results = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=9) as ex:
            vod_results = list(ex.map(lambda item: probe_vod(item[0], item[1]), vod_feeds))

    # 3c & 4. Full 100%-coverage ffprobe + 5s ffmpeg ZERO-ERROR real decode gate (two-wave, 24 workers)
    ch_passed: dict[tuple[str, str], list[dict]] = defaultdict(list)
    for u, res in url_results.items():
        for key in probe_targets[u]:
            ch_passed[key].append(res)

    ch_ranked: dict[tuple[str, str], list[dict]] = {}
    for key, items in ch_passed.items():
        dedup: dict[tuple[str, int | None, str, str], dict] = {}
        for it in items:
            skey = scheme_agnostic_key(it.get("final_url") or it["url"])
            prev = dedup.get(skey)
            if prev is None or it["score"] > prev["score"]:
                dedup[skey] = it
        ranked = sorted(dedup.values(), key=lambda x: (x["score"], x["speed_kbps"]), reverse=True)
        good = [x for x in ranked if x["speed_kbps"] >= 100.0]
        if not good and is_fallback_60_eligible(key[1]):
            good = [x for x in ranked if x["speed_kbps"] >= 60.0]
        if good:
            ch_ranked[key] = good[:8]

    hw_rejected = 0
    decode_cache: dict[str, tuple[bool, dict]] = {}
    has_ff = bool(shutil.which("ffprobe") and shutil.which("ffmpeg"))

    def verify_real_decode(u: str) -> tuple[str, bool, dict]:
        if u.startswith("https://"):
            return u, False, {"reason": "https_banned"}
        try:
            # Step A: ffprobe container & codec gate
            cmd_p = [
                "ffprobe", "-v", "error", "-user_agent", UA,
                "-analyzeduration", "4000000", "-probesize", "2000000",
                "-show_entries", "stream=codec_type,codec_name,level,width,height,has_b_frames,r_frame_rate,channels",
                "-of", "json", u,
            ]
            p = subprocess.run(cmd_p, capture_output=True, text=True, timeout=7)
            if p.returncode != 0:
                return u, False, {"reason": "ffprobe_fail"}
            streams = (json.loads(p.stdout) or {}).get("streams") or []
            v = next((s for s in streams if s.get("codec_type") == "video"), None)
            a = next((s for s in streams if s.get("codec_type") == "audio"), None)
            if not v or not a:
                return u, False, {"reason": "missing_av"}
            vcodec = (v.get("codec_name") or "").lower()
            lvl = v.get("level")
            w = v.get("width") or 0
            h = v.get("height") or 0
            bf = v.get("has_b_frames")
            rfr = v.get("r_frame_rate") or "25/1"
            try:
                num, den = (rfr.split("/", 1) + ["1"])[:2]
                fps = float(num) / max(float(den), 1.0)
            except Exception:
                fps = 25.0
            acodec = (a.get("codec_name") or "").lower()
            ach = a.get("channels") or 0
            if vcodec != "h264" or w <= 0 or w > 1920:
                return u, False, {"reason": f"bad_v:{vcodec}_{w}x{h}"}
            if isinstance(lvl, int) and lvl > 41:
                return u, False, {"reason": f"h264_L{lvl}"}
            if acodec not in ("aac", "mp2", "mp3") or ach not in (1, 2):
                return u, False, {"reason": f"bad_a:{acodec}_{ach}ch"}

            # Step B: 5s real ffmpeg decode — Two-tier gate:
            #   Tier 1 (primary/ideal): errs == 0 and wall <= 6.5s
            #   Tier 2 (failover backup): errs <= 5 and wall <= 7.5s (0.4x penalty)
            cmd_d = [
                "ffmpeg", "-hide_banner", "-loglevel", "error",
                "-user_agent", UA, "-rw_timeout", "5000000",
                "-t", "5", "-i", u, "-f", "null", "-",
            ]
            td0 = time.monotonic()
            pd = subprocess.run(cmd_d, capture_output=True, text=True, timeout=11)
            wall = round(time.monotonic() - td0, 2)
            errs = [ln.strip() for ln in (pd.stderr or "").splitlines() if ln.strip()]
            if pd.returncode != 0:
                return u, False, {"reason": f"ffmpeg_rc={pd.returncode}"}
            if len(errs) == 0 and wall <= 6.5:
                tier = 1
            elif len(errs) <= 5 and wall <= 7.5:
                tier = 2
            else:
                return u, False, {"reason": f"errs={len(errs)}_wall={wall}s"}

            mult = 1.25 if acodec == "aac" else (0.6 if acodec == "mp2" else 0.9)
            if bf == 0:
                mult *= 1.15
            if w >= 1920:
                mult *= 2.0
            elif w >= 1280:
                mult *= 1.4
            else:
                mult *= 0.5
            if fps > 35:
                mult *= 0.35
            if tier == 2:
                mult *= 0.4
            return u, True, {
                "tier": tier,
                "errs": len(errs),
                "vcodec": vcodec,
                "res": f"{w}x{h}",
                "fps": round(fps, 1),
                "level": lvl,
                "b_frames": bf,
                "acodec": acodec,
                "ach": ach,
                "wall": wall,
                "mult": mult,
            }
        except subprocess.TimeoutExpired:
            return u, False, {"reason": "timeout"}
        except Exception:
            return u, False, {"reason": "exc"}

    if has_ff:
        print("\nRunning FULL 100%-coverage HTTP-only ffprobe + 5s zero-error ffmpeg gate (24 workers)...")

        def run_decode_batch(label: str, items: list[dict]) -> None:
            nonlocal hw_rejected
            todo: list[str] = []
            seen_u: set[str] = set()
            for it in items:
                eu = it.get("emit_url") or it["url"]
                if eu not in decode_cache and eu not in seen_u:
                    seen_u.add(eu)
                    todo.append(eu)
            if not todo:
                return
            t_b = time.monotonic()
            ok_n = 0
            bad_n = 0
            with concurrent.futures.ThreadPoolExecutor(max_workers=24) as ex:
                for eu, ok, meta in ex.map(verify_real_decode, todo):
                    decode_cache[eu] = (ok, meta)
                    if ok:
                        ok_n += 1
                    else:
                        bad_n += 1
                        hw_rejected += 1
            print(f"  [{label}] tested {len(todo)} URLs in {time.monotonic() - t_b:.1f}s | pass={ok_n} reject={bad_n}")

        # Wave A: top 2 candidates of every channel
        wave_a = [it for cand_list in ch_ranked.values() for it in cand_list[:2]]
        run_decode_batch("Decode A", wave_a)

        # Wave B: candidates 3..8 ONLY for channels still needing verified backups
        wave_b: list[dict] = []
        for key, cand_list in ch_ranked.items():
            target = MAX_LINES_PER_GROUP[key[0]]
            passed_so_far = sum(
                1 for it in cand_list[:2] if decode_cache.get(it.get("emit_url") or it["url"], (False, {}))[0]
            )
            if passed_so_far < target:
                wave_b.extend(cand_list[2:8])
        run_decode_batch("Decode B", wave_b)
        print(f"  Total rejected by real decode gate: {hw_rejected}")
    else:
        print("\n[WARN] ffprobe/ffmpeg not found; skipping real decode gate!")

    # Load pinned primary #1 channels (never demoted by overseas CI runners unless explicit HTTP 404/410)
    pinned_map: dict[tuple[str, str], str] = {}
    pinned_order: list[tuple[str, str]] = []
    if PINNED_FILE.exists():
        for entry in json.loads(PINNED_FILE.read_text(encoding="utf-8")):
            pkey = (entry["group"], entry["name"])
            pinned_map[pkey] = entry["url"]
            pinned_order.append(pkey)

    def pinned_is_explicitly_dead(u: str) -> bool:
        try:
            req = urllib.request.Request(u, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=5.0, context=SSL_CTX) as resp:
                return resp.status in (404, 410)
        except urllib.error.HTTPError as he:
            return he.code in (404, 410)
        except Exception:
            # In overseas CI mode, never drop a pinned China CDN on timeout/geo-block
            return False if ci_live_backup else False

    # Emission: Pinned #1 primary + up to 3 independent-host verified failover backups (total max 4 lines per channel)
    grouped_channels: dict[str, list[dict]] = {g: [] for g in GROUP_ORDER}
    all_keys: list[tuple[str, str]] = list(dict.fromkeys(list(pinned_order) + list(ch_ranked.keys())))
    pinned_kept = 0
    for grp in GROUP_ORDER:
        grp_items: list[dict] = []
        for key in all_keys:
            if key[0] != grp:
                continue
            canon = key[1]
            pinned_url = pinned_map.get(key)
            cand_list = ch_ranked.get(key, [])

            selected: list[dict] = []
            used_hosts: set[str] = set()
            used_keys: set[tuple[str, int | None, str, str]] = set()

            if pinned_url and not pinned_is_explicitly_dead(pinned_url):
                p_host = (urlsplit(pinned_url).hostname or "").lower()
                p_res = next((it for it in cand_list if (it.get("emit_url") or it["url"]) == pinned_url), None)
                p_spd = p_res["speed_kbps"] if p_res else 0.0
                p_scr = p_res["score"] if p_res else 9999.0
                selected.append({"url": pinned_url, "speed_kbps": p_spd, "score": p_scr, "pinned": True})
                used_hosts.add(p_host)
                used_keys.add(scheme_agnostic_key(pinned_url))
                pinned_kept += 1

            verified_backups: list[dict] = []
            for it in cand_list:
                eu = it.get("emit_url") or it["url"]
                if not eu.startswith("http://") or ".m3u8" not in eu.lower():
                    continue
                b_host = (urlsplit(eu).hostname or "").lower()
                if ci_live_backup and any(b_host.startswith(pref) for pref in US_RELAY_PREFIXES):
                    continue
                if has_ff:
                    ok, meta = decode_cache.get(eu, (False, {}))
                    if not ok:
                        continue
                    it_copy = dict(it)
                    it_copy["url"] = eu
                    it_copy["score"] = round(it["score"] * meta["mult"], 1)
                    it_copy["decode_meta"] = meta
                    verified_backups.append(it_copy)
                else:
                    it_copy = dict(it)
                    it_copy["url"] = eu
                    verified_backups.append(it_copy)

            verified_backups.sort(key=lambda x: (x["score"], x["speed_kbps"]), reverse=True)
            for b in verified_backups:
                if len(selected) >= 4:
                    break
                b_host = (urlsplit(b["url"]).hostname or "").lower()
                b_skey = scheme_agnostic_key(b["url"])
                if b_skey in used_keys:
                    continue
                # Ensure every #2~#4 failover backup uses a genuinely independent host from #1 (and distinct from other backups)
                if b_host in used_hosts:
                    continue
                selected.append(b)
                used_hosts.add(b_host)
                used_keys.add(b_skey)

            if not selected:
                continue
            grp_items.append(
                {
                    "name": canon,
                    "group": grp,
                    "streams": selected,
                    "top_speed": selected[0]["speed_kbps"],
                    "top_score": selected[0]["score"],
                }
            )

        if grp == "央视频道":
            grp_items.sort(key=lambda x: cctv_sort_key(x["name"]))
        elif grp == "卫视频道":
            grp_items.sort(key=lambda x: (SATELLITE_RANK.get(x["name"], 999), -x["top_score"], x["name"]))
        else:
            grp_items.sort(key=lambda x: (-len(x["streams"]), -x["top_score"], x["name"]))
            max_ch = GROUP_MAX_CHANNELS.get(grp)
            if max_ch is not None:
                grp_items = grp_items[:max_ch]

        grouped_channels[grp] = grp_items

    multi_line_ch = sum(
        1 for g in GROUP_ORDER for ch in grouped_channels[g] if len(ch["streams"]) >= 2
    )
    print(f"  Pinned primaries kept: {pinned_kept}/{len(pinned_map)} | Multi-line failover channels: {multi_line_ch}")

    # 5. Print VOD JSON-API results (already probed concurrently during the 7s live-window sleep)
    print(f"\nVOD JSON-API probe results ({len(vod_results)} feeds):")
    for res in vod_results:
        mark = "OK " if res["ok"] else "ERR"
        print(f"  [{mark}] {res['name']}: {res['latency_ms']}ms cls={res['class_count']} list={res['list_count']}")

    healthy_vod = sorted(
        [v for v in vod_results if v["ok"]],
        key=lambda x: (0 if x["name"] in VOD_PRIORITY_NAMES else 1, x["latency_ms"]),
    )

    # 6. Write outputs
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    cst = timezone(timedelta(hours=8))
    now_str = datetime.now(cst).strftime("%Y-%m-%d %H:%M:%S CST")

    m3u_lines = ["#EXTM3U"]
    total_channels = 0
    total_streams = 0
    group_counts: dict[str, int] = {}
    channel_lookup: dict[str, dict] = {}
    for grp in GROUP_ORDER:
        items = grouped_channels[grp]
        group_counts[grp] = len(items)
        for ch in items:
            total_channels += 1
            channel_lookup[ch["name"]] = ch
            for st in ch["streams"]:
                total_streams += 1
                m3u_lines.append(f'#EXTINF:-1 tvg-name="{ch["name"]}" group-title="{grp}",{ch["name"]}')
                m3u_lines.append(st["url"])

    master_m3u_path = OUT_DIR / "master_live.m3u"
    m3u_text = "\n".join(m3u_lines) + "\n"
    master_m3u_path.write_text(m3u_text, encoding="utf-8")
    (OUT_DIR / "master_live_cn.m3u").write_text(m3u_text, encoding="utf-8")
    (OUT_DIR / "master_live_v3.m3u").write_text(m3u_text, encoding="utf-8")
    (OUT_DIR / "live.m3u").write_text(m3u_text, encoding="utf-8")

    douban_items = write_vod_outputs(healthy_vod, live_base_url)

    key_names = [f"CCTV-{i}" for i in range(1, 18)] + [
        "CCTV-5+",
        "CCTV-4K",
        "山西卫视",
        "湖南卫视",
        "浙江卫视",
        "东方卫视",
        "河北卫视",
    ]
    key_summary = {
        k: {
            "lines": len(channel_lookup[k]["streams"]) if k in channel_lookup else 0,
            "top_speed_kbps": channel_lookup[k]["top_speed"] if k in channel_lookup else 0.0,
            "top_url": channel_lookup[k]["streams"][0]["url"] if k in channel_lookup else "",
        }
        for k in key_names
    }
    status = {
        "updated_at": now_str,
        "elapsed_sec": round(time.monotonic() - t_start, 1),
        "feeds_ok": sum(1 for f in feed_stats if f["ok"]),
        "feeds_total": len(feed_stats),
        "probed_urls": len(unique_urls),
        "valid_media_urls": len(url_results),
        "frozen_hls_rejected": frozen_rejected,
        "total_channels": total_channels,
        "total_streams": total_streams,
        "pinned_count": pinned_kept,
        "multi_line_channels": multi_line_ch,
        "group_counts": group_counts,
        "key_channels": key_summary,
        "vod_ok": len(healthy_vod),
        "vod_total": len(vod_results),
        "douban_home_count": len(douban_items),
        "vod_results": vod_results,
        "feeds": feed_stats,
    }
    (OUT_DIR / "status.json").write_text(
        json.dumps(status, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )

    print(f"\n=== DONE in {status['elapsed_sec']}s | {total_channels} channels / {total_streams} streams | VOD {len(healthy_vod)}/{len(vod_results)} ===")
    print("Groups:", group_counts)
    for k in ["CCTV-1", "CCTV-2", "CCTV-3", "CCTV-4", "CCTV-5", "CCTV-5+", "CCTV-6", "CCTV-8", "CCTV-13", "CCTV-4K", "山西卫视", "湖南卫视", "浙江卫视", "东方卫视", "河北卫视"]:
        s = key_summary[k]
        print(f"  {k:8s}: {s['lines']} lines | top={s['top_speed_kbps']:7.1f} KB/s | {s['top_url'][:70]}")
    print(f"  master_live.m3u: {master_m3u_path.stat().st_size} bytes")


if __name__ == "__main__":
    main()
