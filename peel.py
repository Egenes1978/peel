#!/usr/bin/env python3
"""peel — automatic multi-layer encoding, cipher & image steganography decoder."""

from __future__ import annotations

import base64
import bz2
import gzip
import hashlib
import html
import io
import json
import lzma
import os
import quopri
import re
import shlex
import shutil
import string
import struct
import subprocess
import sys
import tempfile
import time
import zipfile
import zlib
from dataclasses import dataclass
from urllib.parse import unquote_to_bytes

VERSION = "1.5.4"

MEANINGFUL = 0.58
MAX_DEPTH = 8
MAX_CLASSICAL = 3
BEAM = 400
MAX_BINARY_NODES = 48
TIMEOUT = 20.0
MAX_FILE_SIZE = 50 * 1024 * 1024
MAX_ZIP_ENTRY_SIZE = 2 * 1024 * 1024

# ─── Language model (English + Turkish, zero dependencies) ───────────────────

_ENGLISH = """
the be to of and a in that have i it for not on with he as you do at this but his by from they we
say her she or an will my one all would there their what so up out if about who get which go me when
make can like time no just him know take people into year your good some could them see other than
then now look only come its over think also back after use two how our work first well way even new
pcap pcapng zip rar elf png jpg jpeg bmp svg gif exif lsb stego extracted decoded encoded hex
base64 base32 base58 base85 rot xor hash md5 sha jwt ctf thm htb flag admin root shell pwn rev
crypto forensics web misc osint payload token auth user pass secret cipher key
want because any these give day most us is are was were been has had did am hi hello world hey flag
secret secrets password message text test testing example welcome thank thanks please yes love life
man woman child great little own old right big high different small large next early young important
few public bad same able here there where why again off always never very much many more such through
down should call still try ask need feel become leave put mean keep let begin seem help talk turn
start show hear play run move live believe hold bring happen write provide sit stand lose pay meet
include continue set learn change lead understand watch follow stop create speak read allow add spend
grow open walk win offer remember consider appear buy wait serve die send expect build stay fall cut
reach kill remain name thing place case week company system program question government number night
point home water room mother area money story fact month lot study book eye job word business issue
side kind head house service friend father power hour game line end member law car city community
president team minute idea kid body information parent face others level office door health person
art war history party result morning reason research girl guy moment air teacher force education foot
boy age policy music computer data network security cyber hacker code key keys decode encode cipher
ciphers crypto cryptography attack defense server file user admin root login linux terminal shell
command university student engineer engineering near east quick brown fox jumps lazy dog lorem ipsum
dolor amet consectetur adipiscing elit congratulations solved challenge capture found dawn noon
midnight meet park tomorrow today tonight yesterday evening river mountain forest ocean sun moon star
sky fire earth wind rain snow spring summer autumn winter red blue green black white yellow gold
silver treasure map hidden hiding agent mission target base north south west left top bottom front
goodbye sorry okay fine nice cool access granted denied token payload exploit reverse shell script
scripts python fast runs control knowledge enough obscurity three four five six seven eight nine ten
dad mom website quotes legend tasks online offline multi layer layers automated plain sight depend
depends strong clever algorithm algorithms reuse short image picture photo pixel metadata comment
archive vault locked unlock unlocked pass passphrase stego steganography
"""

_TURKISH = """
bir için ile ama çok daha gibi yok ben sen biz siz onlar merhaba dünya nasıl evet hayır tamam selam
şifre gizli mesaj bugün yarın dün okul üniversite öğrenci güvenlik sistem bilgisayar bayrak anahtar
nedir değil kadar sonra önce şimdi burada orada nerede kim ne zaman neden niçin hiç bütün hepsi çünkü
fakat veya olarak olan oldu olur olacak güzel iyi kötü büyük küçük yeni eski doğru yanlış kolay zor
deneme test örnek yazı metin kod çözme kırma kırıldı bulundu başarılı hata kullanıcı yönetici giriş
çıkış dosya klasör sunucu ağ internet veri bilgi güvenlik siber saldırı savunma komut satırı terminal
program uygulama yazılım geliştirme mühendis proje çalışma zaman gün gece sabah akşam hayat insan
arkadaş aile ev oda su yemek para kitap göz iş kelime konu taraf baş hizmet güç oyun son üye şehir
dakika fikir bilgi sonuç sebep araştırma öğretmen eğitim müzik teknoloji teşekkürler lütfen özür
hoşgeldin görüşürüz dikkat tehlike uyarı görev hedef gizlidir çözüldü tebrikler resim fotoğraf parola
kripto kriptografi şifreli şifreleme
"""

_TR_FOLD_INIT = str.maketrans("çğıöşüÇĞİÖŞÜ", "cgiosucgiosu")
_TR_RAW_WORDS = set(_TURKISH.split())
WORDS = set(_ENGLISH.split()) | _TR_RAW_WORDS | {w.translate(_TR_FOLD_INIT) for w in _TR_RAW_WORDS if len(w) >= 4}
SEG_WORDS = {w for w in WORDS if len(w) >= 3}
MAX_SEG = max(map(len, SEG_WORDS))


def _load_system_words() -> set[str]:
    extra: set[str] = set()
    for path in ("/usr/share/dict/words", "/usr/share/dict/american-english"):
        if not os.path.isfile(path):
            continue
        try:
            with open(path, encoding="utf-8", errors="ignore") as f:
                for line in f:
                    w = line.strip()
                    if 3 <= len(w) <= 20 and w.isascii() and w.isalpha() and w.islower():
                        extra.add(w)
            if extra:
                break
        except OSError:
            pass
    return extra


_SYS_WORDS = _load_system_words()

_EN_BIGRAMS = set("""
th he in er an re on at en nd ti es or te of ed is it al ar st to nt ng se ha as ou io le ve co me
de hi ri ro ic ne ea ra ce li ch ll be ma si om ur ca el ta la ns di fo ho pe ec pr no ct us ac ot
il tr ly nc et ut ss so rs un lo wa ge ie wh ee wi em ad ol rt po we na ul ni ts mo ow pa im mi ai
sh ir su id os iv ia am fi ci vi pl ig tu ev ld ry mp fe bl ab gh ty op wo sa ay ex
gr cr ph pt sc au lt mu br dr fr cl fl gl sp sl sk ye ip ds ck oo tt pp mm nn dd ff rr rm rn rp
""".split())

_TR_BIGRAMS = set("""
la ar an er in en de le ir da al ri ka ra ma el ak ta at ya bi il me ne te ek ik ki li si di ni ti
yi mi gi ci as ay az ba be bo bu ca ce do du ed em es et ev ey fa ga ge go gu ha he hi ho hu im ip
is iy iz ke ko ku lo lu mo mu na no nu od ok ol om on op or os ot oy oz pa pe pi po pu re ro ru sa
se so su to tu uc uk ul um un up ur us ut uy uz va ve vi ye yo yu za ze zi am ap av st nd nt rk rl
rd rt lt ld ln lm lk lp ls lb mb mp nk ng nc ns
ça çe çi ço çu aç eç iç oç uç ğa ğe ğı ği ğu ağ eğ ığ iğ oğ uğ şa şe şı şi şo şu aş eş ış iş oş uş
öç öd ök öl öm ön ör ös öt oy öz bö dö gö kö mö sö tö yö üç üd ük ül üm ün ür üs üt üy üz bü cü dü gü hü kü lü mü nü rü sü tü yü zü
ıd ık ıl ım ın ıp ır ıs ıt ıy ız bı cı çı dı fı gı hı kı lı mı nı pı rı sı şı tı vı yı zı
""".split())

_VOWELS = set("aeiouıöü")
_TR_FOLD = str.maketrans("çğıöşüÇĞİÖŞÜ", "cgiosucgiosu")

_EN_FREQ = [x / 100 for x in (
    8.17, 1.29, 2.78, 4.25, 12.70, 2.23, 2.02, 6.09, 6.97, 0.15, 0.77, 4.03, 2.41,
    6.75, 7.51, 1.93, 0.10, 5.99, 6.33, 9.06, 2.76, 0.98, 2.36, 0.15, 1.97, 0.07,
)]
_TR_FREQ = [x / 100 for x in (
    11.92, 2.84, 2.12, 4.71, 8.91, 0.46, 2.38, 1.21, 13.71, 0.03, 4.68, 5.92, 3.75,
    7.49, 3.24, 0.89, 0.01, 6.72, 4.79, 3.31, 5.09, 0.96, 0.01, 0.01, 3.34, 1.50,
)]

ESCAPE_RE = re.compile(r"%[0-9A-Fa-f]{2}|\\u[0-9a-fA-F]{4}|&(?:#\d+|#x[0-9a-fA-F]+|[A-Za-z]+);")
FLAG_RE = re.compile(
    r"(?i)\b(?:flag|ctf|thm|tryhackme|htb|crypto|picoctf|hackthebox|[a-z0-9_]{0,12}ctf)\{[ -~]{1,}\}|https?://\S+"
)
FLAG_BYTES_RE = re.compile(
    rb"(?i)\b(?:flag|ctf|thm|tryhackme|htb|crypto|picoctf|hackthebox|[a-z0-9_]{0,12}ctf)\{[ -~]{1,200}\}"
)
WORD_RE = re.compile(r"[^\W\d_]+")
CHUNK_SPLIT_RE = re.compile(r"(?:\s|\.{2,}|/|—|–|_)+")
PURE_WORD_RE = re.compile(r"^[^\W\d_]+(?:['’\-][^\W\d_]+)*$")
NUM_RE = re.compile(r"^\d+(?:[.,:/\-]\d+)*%?$")
PURE_HEX_RE = re.compile(r"^[0-9a-fA-F]{4,}$")
_TRIM_PUNCT = '.,!?;:"\'()«»-…'
PRINTABLE_BYTES = bytes(range(32, 127)) + b"\t\n\r"


def _printable_ratio(s: str) -> float:
    return sum(ch.isprintable() or ch in "\n\r\t" for ch in s) / len(s) if s else 0.0


def _is_magic(b: bytes) -> bool:
    return (
        b[:2] == b"\x1f\x8b"
        or b[:3] == b"BZh"
        or b[:6] == b"\xfd7zXZ\x00"
        or (len(b) > 2 and b[0] == 0x78 and b[1] in (0x01, 0x5E, 0x9C, 0xDA))
    )


def _coverage(token: str) -> int:
    n = len(token)
    best = [0] * (n + 1)
    for i in range(1, n + 1):
        b = best[i - 1]
        for length in range(3, min(MAX_SEG, i) + 1):
            if token[i - length:i] in SEG_WORDS:
                v = best[i - length] + length
                if v > b:
                    b = v
        best[i] = b
    return best[n]


def _chi_lang(s: str) -> tuple[float, int]:
    folded = s[:8192].translate(_TR_FOLD).lower()
    counts = [folded.count(c) for c in "abcdefghijklmnopqrstuvwxyz"]
    n = sum(counts)
    if not n:
        return 1e9, 0
    return min(
        sum((counts[i] - n * f[i]) ** 2 / (n * f[i]) for i in range(26))
        for f in (_EN_FREQ, _TR_FREQ)
    ), n


def _case_penalty(raw_tokens: list[str]) -> float:
    if not raw_tokens:
        return 0.0
    weird = sum(
        1 for t in raw_tokens
        if len(t) >= 3 and not (t.islower() or t.isupper() or (t[0].isupper() and t[1:].islower()))
    )
    return weird / len(raw_tokens)


def _bigram_score(tokens: list[str]) -> float:
    total_bg = en_hits = tr_hits = vowels = letters = bad_clusters = 0
    for tok in tokens:
        n = len(tok)
        letters += n
        cluster_lim = 5 if n >= 18 else 4
        c_run = 0
        for c in tok:
            if c in _VOWELS:
                vowels += 1
                c_run = 0
            else:
                c_run += 1
                if c_run >= cluster_lim:
                    bad_clusters += 1
                    c_run = -999
        for i in range(n - 1):
            bg = tok[i:i + 2]
            total_bg += 1
            if bg in _EN_BIGRAMS:
                en_hits += 1
            if bg in _TR_BIGRAMS:
                tr_hits += 1
    if total_bg < 4 or letters < 5:
        return 0.0
    best_r = max(en_hits / total_bg, tr_hits / total_bg)
    vr = vowels / letters
    if vr < 0.22 or vr > 0.65:
        best_r *= 0.4
    if bad_clusters:
        best_r *= max(0.2, 1.0 - 0.5 * (bad_clusters / max(len(tokens), letters / 6.0)))
    return best_r


def _extract_clean_words(s: str) -> tuple[list[str], int]:
    clean: list[str] = []
    dirty = 0
    for chunk in CHUNK_SPLIT_RE.split(s.strip()):
        if not chunk:
            continue
        core = chunk.strip(_TRIM_PUNCT)
        if not core:
            continue
        if PURE_WORD_RE.fullmatch(core):
            clean.append(core)
        elif NUM_RE.fullmatch(core):
            continue
        else:
            dirty += 1
    return clean, dirty


_NATO_WORDS = {
    "alfa": "A", "alpha": "A", "bravo": "B", "charlie": "C", "delta": "D",
    "echo": "E", "foxtrot": "F", "golf": "G", "hotel": "H", "india": "I",
    "juliett": "J", "juliet": "J", "kilo": "K", "lima": "L", "mike": "M",
    "november": "N", "oscar": "O", "papa": "P", "quebec": "Q", "romeo": "R",
    "sierra": "S", "tango": "T", "uniform": "U", "victor": "V", "whiskey": "W",
    "x-ray": "X", "xray": "X", "yankee": "Y", "zulu": "Z",
    "zero": "0", "one": "1", "two": "2", "three": "3", "four": "4",
    "five": "5", "six": "6", "seven": "7", "eight": "8", "nine": "9", "niner": "9",
}


_CORE_FLAG_PREFIXES = frozenset({
    "flag", "ctf", "thm", "tryhackme", "htb", "crypto", "picoctf", "hackthebox",
})


_PLAUSIBLE_NUM_RE = re.compile(
    r"(?:^|[^0-9])(?:19[89]\d|20[0-3]\d|1337|1234|0000)(?:$|[^0-9])"
    r"|(?i:(?:rot(?:13|18|47)|base(?:32|45|58|62|64|85|91)|utf(?:8|16|32)"
    r"|sha(?:1|224|256|384|512)|md5|rc4|aes(?:128|256)))"
)


def _dict_word_ratio(s: str) -> float:
    toks = [t.lower() for t in re.findall(r"[A-Za-z]+", s)]
    if not toks:
        return 0.0
    total = sum(map(len, toks))
    hits = sum(len(t) for t in toks if t in WORDS or (_SYS_WORDS and t in _SYS_WORDS))
    return hits / max(total, 1)


def _looks_like_encoded_token(s: str) -> bool:
    if len(s) < 24 or " " in s or "\n" in s or "\t" in s:
        return False
    non_alpha = sum(1 for c in s if not ("a" <= c <= "z" or "A" <= c <= "Z"))
    if non_alpha / len(s) > 0.25:
        return True
    alphas = [c for c in s[:160] if "a" <= c <= "z" or "A" <= c <= "Z"]
    if len(alphas) >= 16:
        has_u = any("A" <= c <= "Z" for c in alphas)
        has_l = any("a" <= c <= "z" for c in alphas)
        if has_u and has_l:
            switches = sum(
                1 for i in range(1, len(alphas))
                if ("A" <= alphas[i] <= "Z") != ("A" <= alphas[i - 1] <= "Z")
            )
            if switches / (len(alphas) - 1) >= 0.30:
                return True
    return False


_HEX_HASH_LEN = {
    32: "MD5 / NTLM",
    40: "SHA-1",
    56: "SHA-224",
    64: "SHA-256",
    96: "SHA-384",
    128: "SHA-512",
}

_STRUCTURED_HASH_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"^[^:\s]+:\$6\$[^:\s]+(?::[^:\s]*){0,8}$"), "SHA-512-Crypt ($6$, shadow)"),
    (re.compile(r"^[^:\s]+:\$5\$[^:\s]+(?::[^:\s]*){0,8}$"), "SHA-256-Crypt ($5$, shadow)"),
    (re.compile(r"^[^:\s]+:\$1\$[^:\s]+(?::[^:\s]*){0,8}$"), "MD5-Crypt ($1$, shadow)"),
    (re.compile(r"^[^:\s]+:\$2[abxy]\$\d{2}\$[./0-9A-Za-z]{53}(?::[^:\s]*){0,8}$"), "bcrypt (shadow)"),
    (re.compile(r"^[^:\s]+:\$y\$[^:\s]+(?::[^:\s]*){0,8}$"), "yescrypt ($y$, shadow)"),
    (re.compile(r"^[^:\s]+:\$argon2(?:i|d|id)\$[^:\s]+(?::[^:\s]*){0,8}$"), "Argon2 (shadow)"),
    (re.compile(r"^[^:\s]+:\$apr1\$[^:\s]+(?::[^:\s]*){0,8}$"), "Apache APR1 MD5 (shadow)"),
    (re.compile(r"^\$1\$[./0-9A-Za-z]{1,16}\$[./0-9A-Za-z]{22}$"), "MD5-Crypt ($1$)"),
    (re.compile(r"^\$apr1\$[./0-9A-Za-z]{1,16}\$[./0-9A-Za-z]{22}$"), "Apache APR1 MD5 ($apr1$)"),
    (re.compile(r"^\$2[abxy]\$\d{2}\$[./0-9A-Za-z]{53}$"), "bcrypt"),
    (re.compile(r"^\$5\$(?:rounds=\d+\$)?[./0-9A-Za-z]{1,16}\$[./0-9A-Za-z]{43}$"), "SHA-256-Crypt ($5$)"),
    (re.compile(r"^\$6\$(?:rounds=\d+\$)?[./0-9A-Za-z]{1,16}\$[./0-9A-Za-z]{86}$"), "SHA-512-Crypt ($6$)"),
    (re.compile(r"^\$y\$[./0-9A-Za-z]+\$[./0-9A-Za-z]+\$[./0-9A-Za-z]+$"), "yescrypt ($y$)"),
    (re.compile(r"^\$argon2(?:i|d|id)\$v=\d+\$m=\d+,t=\d+,p=\d+\$[A-Za-z0-9+/=]+\$[A-Za-z0-9+/=]+$"), "Argon2"),
    (re.compile(r"^\$[PH]\$[./0-9A-Za-z]{31}$"), "WordPress / phpBB phpass"),
    (re.compile(r"^(?:\$pbkdf2-sha(?:1|256|512)\$|pbkdf2_sha(?:1|256|512)\$)\S+$"), "PBKDF2"),
    (re.compile(r"^\$krb5(?:tgs|asrep|pa)\$\S+$"), "Kerberos (krb5)"),
    (re.compile(r"^\$(?:office|zip2|pkzip2?|rar3|rar5|pdf|sshng|7z|keepass|bitcoin)\$\S+$"), "Archive / Document Hash"),
    (re.compile(r"^\*[0-9a-fA-F]{40}$"), "MySQL 4.1+ (SHA1)"),
    (re.compile(r"^\{(?:SSHA|SHA|MD5|SMD5|SHA256|SHA512)\}[A-Za-z0-9+/=]{16,}$"), "LDAP Hash"),
    (re.compile(r"^[^:\s]+:[^:\s]*:[0-9a-fA-F]{32}:[0-9a-fA-F]{32}:::$"), "Windows SAM (LM:NTLM)"),
    (re.compile(r"^[^:\s]+::[^:\s]*:[0-9a-fA-F]{16}:[0-9a-fA-F]{32}:[0-9a-fA-F]{16,}$"), "NetNTLMv2"),
    (re.compile(r"^[0-9a-fA-F]{32}:[0-9a-fA-F]{32}$"), "LM:NTLM (or salted MD5)"),
)


def detect_hash(text: str, structured_only: bool = False) -> tuple[str, str] | None:
    s = text.strip()
    if not s or len(s) > 2048 or "\n" in s or "\r" in s:
        return None
    for pat, label in _STRUCTURED_HASH_PATTERNS:
        if pat.match(s):
            return label, s
    if structured_only:
        return None
    if len(s) in _HEX_HASH_LEN and re.fullmatch(r"[0-9a-fA-F]+", s) and len(set(s.lower())) > 2:
        return _HEX_HASH_LEN[len(s)], s
    if s.count(":") == 1 and not any(c.isspace() for c in s):
        left, right = s.split(":", 1)
        if (
            len(left) in _HEX_HASH_LEN
            and re.fullmatch(r"[0-9a-fA-F]+", left)
            and len(set(left.lower())) > 2
            and 1 <= len(right) <= 128
            and all(32 < ord(c) < 127 for c in right)
        ):
            return f"{_HEX_HASH_LEN[len(left)]} (salted)", s
        if (
            len(right) in _HEX_HASH_LEN
            and re.fullmatch(r"[0-9a-fA-F]+", right)
            and len(set(right.lower())) > 2
            and 1 <= len(left) <= 128
            and all(32 < ord(c) < 127 for c in left)
        ):
            return f"{_HEX_HASH_LEN[len(right)]} (user/salt:hash)", s
    return None


_KNOWN_MIXED_FLAG_PREFIXES = {"picoctf", "hackthebox", "tryhackme", "cybersec", "uctf", "ductf"}


def _valid_flag_prefix_case(raw_prefix: str) -> bool:
    if raw_prefix.islower() or raw_prefix.isupper():
        return True
    if raw_prefix.lower() in _KNOWN_MIXED_FLAG_PREFIXES:
        return True
    if raw_prefix.endswith(("CTF", "ctf")) and len(raw_prefix) >= 4:
        stem = raw_prefix[:-3]
        return stem.islower() or stem.isupper() or stem.istitle()
    return False


def _flag_inner_quality(m_str: str) -> float:
    if "{" not in m_str or "}" not in m_str:
        return 0.5
    inner = m_str.split("{", 1)[1].rsplit("}", 1)[0]
    if not inner:
        return 0.0
    if len(inner) <= 3:
        return 0.85 if re.fullmatch(r"[A-Za-z0-9_\-]+", inner) else 0.0
    bad_sym = sum(1 for c in inner if not (c.isalnum() or c in "_-{}@!?.:$"))
    if bad_sym / len(inner) > 0.15 or len(inner) > 96:
        return 0.0
    toks = [t.lower() for t in re.findall(r"[A-Za-z]+", inner)]
    if not toks:
        return 0.65 if re.fullmatch(r"[0-9_\-]+", inner) else 0.10
    total = sum(map(len, toks))
    hits = sum(len(t) for t in toks if t in WORDS or (_SYS_WORDS and t in _SYS_WORDS))
    if len(inner) >= 8 and hits == 0 and _looks_like_encoded_token(inner):
        return 0.0
    chi, cnt = _chi_lang(inner)
    chi_sc = 1.0 / (1.0 + (chi / max(cnt * 3.0, 1.0))) if cnt else 0.3
    num_bonus = 0.04 if _PLAUSIBLE_NUM_RE.search(inner) else 0.0
    q = min(1.0, 0.65 * (hits / max(total, 1)) + 0.35 * chi_sc + num_bonus)
    if len(inner) >= 10 and hits == 0 and num_bonus == 0.0 and q < 0.25:
        return 0.0
    return q


def _flag_score(m_str: str) -> float:
    if "{" not in m_str:
        return 0.95
    raw_prefix = m_str.split("{", 1)[0]
    if not _valid_flag_prefix_case(raw_prefix):
        return 0.0
    prefix = raw_prefix.lower()
    q = _flag_inner_quality(m_str)
    if q <= 0.05:
        return 0.0
    if prefix in _CORE_FLAG_PREFIXES:
        base = 0.93
    else:
        stem = prefix[:-3] if prefix.endswith("ctf") else prefix
        if len(stem) >= 3 and (stem in WORDS or (_SYS_WORDS and stem in _SYS_WORDS)):
            base = 0.91
        else:
            base = 0.86
    return base + 0.07 * q


def _has_trailing_ws_stego(s: str) -> bool:
    if " " not in s or "\t" not in s or "\n" not in s:
        return False
    trails = [m.group(0) for line in s.splitlines() if (m := re.search(r"[ \t]+$", line))]
    if len(trails) < 2:
        return False
    stream = "".join(trails)
    if len(stream) < 16 or len(stream) % 8 != 0 or " " not in stream or "\t" not in stream:
        return False
    for zero_ch in (" ", "\t"):
        bits = "".join("0" if c == zero_ch else "1" for c in stream)
        out = bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8))
        if _is_text(out) or _is_magic(out):
            return True
    return False


def text_score(data: bytes) -> float:
    n = len(data)
    if not n or n > 60_000_000:
        return 0.0
    if data.isascii():
        if len(data.translate(None, PRINTABLE_BYTES)) > 0.05 * n:
            return 0.0
        s = data.decode("ascii")
    else:
        try:
            s = data.decode("utf-8")
        except UnicodeDecodeError:
            return 0.0
        s_pr = s[:65536] if len(s) > 65536 else s
        if _printable_ratio(s_pr) < 0.95:
            return 0.0

    # Check encoded/hidden layers BEFORE FLAG_RE so URL-encoded links, zero-width
    # and trailing whitespace stego embedded in plain text are always peeled.
    if ESCAPE_RE.search(s):
        return 0.0
    zw_cnt = s.count("\u200b") + s.count("\u200c")
    if zw_cnt >= 8 and zw_cnt % 8 == 0:
        return 0.0
    if _has_trailing_ws_stego(s):
        return 0.0
    m_flag = FLAG_RE.search(s)
    if m_flag:
        return _flag_score(m_flag.group(0))
    nato_parts = [p.strip(".,!?;:/").lower() for p in s.split() if p.strip(".,!?;:/")]
    if len(nato_parts) >= 4 and sum(p in _NATO_WORDS for p in nato_parts) / len(nato_parts) >= 0.85:
        return 0.0
    if s.count("\t") >= 2 and " " not in s:
        return 0.0

    s_eval = s[:4096] if len(s) > 4096 else s
    raw_tokens, dirty = _extract_clean_words(s_eval)
    if not raw_tokens:
        return 0.0
    clean_ratio = len(raw_tokens) / (len(raw_tokens) + dirty)
    if clean_ratio < 0.50:
        return 0.0

    tokens = [t.lower() for t in raw_tokens]
    if len(tokens) >= 12 and len(set(tokens)) <= 2:
        return 0.0
    total = sum(map(len, tokens))
    if total < 3:
        if len(tokens) == 1 and dirty == 0 and tokens[0] in ("a", "i", "o", "ok", "no", "hi", "ve", "ne", "bu", "su", "ev"):
            return 0.85
        return 0.0

    nonspace = sum(1 for ch in s_eval if not ch.isspace())
    letter_frac = total / max(nonspace, 1)
    lf_scale = min(1.0, letter_frac / 0.7) * clean_ratio

    hit = 0.0
    for tok in tokens:
        if tok in WORDS:
            hit += len(tok)
        elif _SYS_WORDS and tok in _SYS_WORDS:
            hit += len(tok) * 0.92
        elif len(tok) >= 6 and len(set(tok[:64])) > 2:
            sample = tok[:500]
            hit += _coverage(sample) * (len(tok) / len(sample))
    dict_score = (hit / total) * lf_scale

    ling_score = 0.0
    stripped = s[:8192].strip()
    cp = _case_penalty(raw_tokens)
    looks_pure_hex = len(s) <= 8192 and len(stripped) % 2 == 0 and PURE_HEX_RE.fullmatch(stripped) is not None
    if (
        total >= 6
        and dirty == 0
        and letter_frac >= 0.72
        and (cp == 0.0 if total < 20 else cp < 0.20)
        and not looks_pure_hex
        and not stripped.endswith("=")
    ):
        bg = _bigram_score(tokens)
        if bg >= 0.70:
            chi, cnt = _chi_lang(s_eval)
            freq_ok = max(0.0, min(1.0, 1.0 - (chi / max(cnt, 1) - 1.2) / 3.0))
            if freq_ok >= 0.60:
                ling_score = min(0.88, bg * freq_ok * 0.88) * lf_scale
                # Short strings (<14 letters) with no dictionary matches are prone to
                # bigram/frequency false positives across Caesar/XOR shifts; damp them.
                if total < 14 and dict_score < 0.35:
                    ling_score = min(ling_score * (total / 14.0), 0.50)

    score = max(dict_score, ling_score)
    if cp >= 0.35:
        score *= max(0.0, 1 - cp)
    return score


# ─── Keyless Decoders ────────────────────────────────────────────────────────

def _text(b: bytes) -> str | None:
    try:
        s = b.decode("utf-8").strip()
    except UnicodeDecodeError:
        return None
    return s or None


def d_compress(b: bytes):
    cap = 16 * 1024 * 1024
    try:
        if b[:2] == b"\x1f\x8b":
            label, out = "Gzip", zlib.decompressobj(31).decompress(b, cap)
        elif len(b) > 2 and b[0] == 0x78 and b[1] in (0x01, 0x5E, 0x9C, 0xDA):
            label, out = "Zlib", zlib.decompressobj().decompress(b, cap)
        elif b[:3] == b"BZh":
            label, out = "Bzip2", bz2.BZ2Decompressor().decompress(b, cap)
        elif b[:6] == b"\xfd7zXZ\x00":
            label, out = "LZMA/XZ", lzma.LZMADecompressor().decompress(b, max_length=cap)
        else:
            return
    except Exception:
        return
    yield label, out


def d_base64(b: bytes):
    s = _text(b)
    if not s:
        return
    t = re.sub(r"\s+", "", s)
    if len(t) < 4:
        return
    if re.fullmatch(r"[A-Za-z0-9+/]+={0,2}", t):
        label, std = "Base64", t
    elif re.fullmatch(r"[A-Za-z0-9_\-]+={0,2}", t):
        label, std = "Base64 (URL-safe)", t.replace("-", "+").replace("_", "/")
    else:
        return
    std += "=" * (-len(std) % 4)
    try:
        yield label, base64.b64decode(std, validate=True)
    except Exception:
        return


def d_base32(b: bytes):
    s = _text(b)
    if not s:
        return
    t = re.sub(r"\s+", "", s)
    if len(t) < 8 or not re.fullmatch(r"[A-Za-z2-7]+=*", t):
        return
    t = t.upper().rstrip("=")
    t += "=" * (-len(t) % 8)
    try:
        yield "Base32", base64.b32decode(t)
    except Exception:
        return


_B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
_B58_MAP = {ch: i for i, ch in enumerate(_B58)}
_B58_RE = re.compile(f"[{_B58}]+")


def d_base58(b: bytes):
    s = _text(b)
    if not s or not (4 <= len(s) <= 8192) or not _B58_RE.fullmatch(s):
        return
    n = 0
    for ch in s:
        n = n * 58 + _B58_MAP[ch]
    pad = len(s) - len(s.lstrip("1"))
    yield "Base58", b"\x00" * pad + n.to_bytes((n.bit_length() + 7) // 8, "big")


_A85_RE = re.compile(r"^(?:<~)?[!-uz\s]+(?:~>)?$")
_B85_RE = re.compile(r"^[0-9A-Za-z!#$%&()*+\-;<=>?@^_`{|}~]+$")


def d_base85(b: bytes):
    s = _text(b)
    if not s or len(s) < 5:
        return
    if _A85_RE.fullmatch(s):
        try:
            yield "Ascii85", base64.a85decode(s, adobe=s.startswith("<~"))
        except Exception:
            pass
    if _B85_RE.fullmatch(s):
        try:
            yield "Base85", base64.b85decode(s)
        except Exception:
            pass


def d_hex(b: bytes):
    s = _text(b)
    if not s:
        return
    t = re.sub(r"(?i)0x|\\x|[\s:,;\-]", "", s)
    if len(t) < 2 or len(t) % 2 or not re.fullmatch(r"[0-9a-fA-F]+", t):
        return
    yield "Hexadecimal", bytes.fromhex(t)


def d_binary(b: bytes):
    s = _text(b)
    if not s:
        return
    parts = s.split()
    if all(re.fullmatch(r"[01]{7,8}", p) for p in parts):
        bits = [p.zfill(8) for p in parts]
    elif re.fullmatch(r"[01]+", s) and len(s) >= 8 and len(s) % 8 == 0:
        bits = [s[i:i + 8] for i in range(0, len(s), 8)]
    else:
        return
    yield "Binary", bytes(int(x, 2) for x in bits)


def _run_bf(code: str, max_steps: int = 250_000) -> bytes | None:
    ops = [c for c in code if c in "+-<>.,[]"]
    if len(ops) < 8 or not re.fullmatch(r"[+-<>.,\[\]\s\r\n]+", code):
        return None
    if "." not in ops:
        return None
    jmp: dict[int, int] = {}
    stack: list[int] = []
    for idx, op in enumerate(ops):
        if op == "[":
            stack.append(idx)
        elif op == "]":
            if not stack:
                return None
            open_i = stack.pop()
            jmp[open_i] = idx
            jmp[idx] = open_i
    if stack:
        return None

    tape = bytearray(30000)
    ptr = 0
    pc = 0
    steps = 0
    out = bytearray()
    n = len(ops)
    while pc < n:
        steps += 1
        if steps > max_steps:
            return None
        op = ops[pc]
        if op == ">":
            ptr = (ptr + 1) % 30000
        elif op == "<":
            ptr = (ptr - 1) % 30000
        elif op == "+":
            tape[ptr] = (tape[ptr] + 1) & 0xFF
        elif op == "-":
            tape[ptr] = (tape[ptr] - 1) & 0xFF
        elif op == ".":
            out.append(tape[ptr])
            if len(out) > 4096:
                return None
        elif op == "[":
            if tape[ptr] == 0:
                pc = jmp[pc]
        elif op == "]":
            if tape[ptr] != 0:
                pc = jmp[pc]
        pc += 1
    return bytes(out) if out else None


def d_brainfuck(b: bytes):
    s = _text(b)
    if not s:
        return
    out = _run_bf(s)
    if out:
        yield "Brainfuck", out


def d_big_decimal(b: bytes):
    s = _text(b)
    if not s:
        return
    digits = re.sub(r"[\s_]+", "", s)
    if len(digits) < 12 or not digits.isdigit():
        return
    try:
        val = int(digits)
    except ValueError:
        return
    if val <= 0:
        return
    byte_len = (val.bit_length() + 7) // 8
    if 2 <= byte_len <= 4096:
        raw_out = val.to_bytes(byte_len, "big")
        yield "Decimal -> Hex/ASCII", raw_out


def d_decimal(b: bytes):
    s = _text(b)
    if not s:
        return
    parts = re.split(r"[\s,;]+", s)
    if len(parts) < 3 or not all(p.isdigit() for p in parts):
        return
    vals = [int(p) for p in parts]
    if all(9 <= v <= 126 for v in vals):
        yield "Decimal ASCII", bytes(vals)
    elif all(1 <= v <= 26 for v in vals):
        yield "A1Z26", "".join(chr(64 + v) for v in vals).encode()


def d_octal(b: bytes):
    s = _text(b)
    if not s:
        return
    parts = re.split(r"[\s,;]+", s)
    if len(parts) < 3 or not all(re.fullmatch(r"[0-7]{2,3}", p) for p in parts):
        return
    vals = [int(p, 8) for p in parts]
    if all(9 <= v <= 126 for v in vals):
        yield "Octal ASCII", bytes(vals)


def d_url(b: bytes):
    s = _text(b)
    if not s or not re.search(r"%[0-9A-Fa-f]{2}", s):
        return
    if " " not in s:
        s = s.replace("+", " ")
    yield "URL encoding", unquote_to_bytes(s)


def d_html(b: bytes):
    s = _text(b)
    if not s or not re.search(r"&(?:#\d+|#x[0-9a-fA-F]+|[A-Za-z]+);", s):
        return
    out = html.unescape(s)
    if out != s:
        yield "HTML entities", out.encode("utf-8")


def d_unicode(b: bytes):
    s = _text(b)
    if not s or not s.isascii() or not re.search(r"\\u[0-9a-fA-F]{4}", s):
        return
    try:
        yield "Unicode escapes", s.encode().decode("unicode_escape").encode("utf-8")
    except Exception:
        return


def d_qp(b: bytes):
    s = _text(b)
    if not s or not re.search(r"=[0-9A-F]{2}", s):
        return
    yield "Quoted-printable", quopri.decodestring(s.encode())


def d_uu(b: bytes):
    s = _text(b)
    if not s or not s.startswith("begin "):
        return
    out = bytearray()
    for line in s.splitlines()[1:]:
        if line.strip() == "end":
            break
        if line:
            try:
                out.extend(base64.binascii.a2b_uu(line))
            except Exception:
                return
    if out:
        yield "UUencode", bytes(out)


_MORSE = {
    ".-": "A", "-...": "B", "-.-.": "C", "-..": "D", ".": "E", "..-.": "F", "--.": "G",
    "....": "H", "..": "I", ".---": "J", "-.-": "K", ".-..": "L", "--": "M", "-.": "N",
    "---": "O", ".--.": "P", "--.-": "Q", ".-.": "R", "...": "S", "-": "T", "..-": "U",
    "...-": "V", ".--": "W", "-..-": "X", "-.--": "Y", "--..": "Z",
    "-----": "0", ".----": "1", "..---": "2", "...--": "3", "....-": "4",
    ".....": "5", "-....": "6", "--...": "7", "---..": "8", "----.": "9",
    ".-.-.-": ".", "--..--": ",", "..--..": "?", "-.-.--": "!", "-....-": "-",
    "-..-.": "/", ".--.-.": "@", "-.--.": "(", "-.--.-": ")", "..--.-": "_",
}


def d_morse(b: bytes):
    s = _text(b)
    if not s or not re.fullmatch(r"[.\-\s/|]+", s) or not re.search(r"[.\-]", s):
        return
    words = []
    for chunk in re.split(r"\s*[|/]\s*|\s{2,}", s):
        letters = []
        for code in chunk.split():
            if code not in _MORSE:
                return
            letters.append(_MORSE[code])
        if letters:
            words.append("".join(letters))
    if words:
        yield "Morse code", " ".join(words).encode()


_BACON_24 = "ABCDEFGHIKLMNOPQRSTUWXYZ"


def d_bacon(b: bytes):
    s = _text(b)
    if not s:
        return
    t = re.sub(r"\s+", "", s)
    if len(t) < 10 or len(t) % 5 or not re.fullmatch(r"[abAB]+", t):
        return
    bits = t.lower().replace("a", "0").replace("b", "1")
    vals = [int(bits[i:i + 5], 2) for i in range(0, len(bits), 5)]
    if max(vals) <= 25:
        yield "Bacon cipher", "".join(chr(65 + v) for v in vals).encode()
    if max(vals) <= 23:
        yield "Bacon cipher (24-letter)", "".join(_BACON_24[v] for v in vals).encode()


def d_jwt(b: bytes):
    import json as _json
    s = _text(b)
    if not s or not re.fullmatch(r"eyJ[A-Za-z0-9_\-]+\.eyJ[A-Za-z0-9_\-]+\.[A-Za-z0-9_\-]*", s):
        return
    parts = s.split(".")
    try:
        hdr = base64.urlsafe_b64decode(parts[0] + "=" * (-len(parts[0]) % 4)).decode()
        pay = base64.urlsafe_b64decode(parts[1] + "=" * (-len(parts[1]) % 4)).decode()
    except Exception:
        return
    lines = [f"Header:  {hdr}", f"Payload: {pay}"]
    try:
        obj = _json.loads(pay)
        if isinstance(obj, dict):
            for k, v in obj.items():
                if isinstance(v, str) and len(v) >= 8:
                    sub = solve(v.encode("utf-8"), max_depth=3, timeout=0.6)
                    if sub and sub.confident and sub.chain:
                        dec_s = sub.data.decode("utf-8", "replace")
                        lines.append(f"Decoded '{k}' ({' -> '.join(sub.chain)}): {dec_s}")
    except Exception:
        pass
    yield "JWT", "\n".join(lines).encode("utf-8")


def d_zerowidth(b: bytes):
    if b"\xe2\x80\x8b" not in b and b"\xe2\x80\x8c" not in b:
        return
    try:
        s = b.decode("utf-8")
    except UnicodeDecodeError:
        return
    bits = "".join("0" if c == "\u200b" else "1" for c in s if c in "\u200b\u200c")
    if len(bits) >= 8 and len(bits) % 8 == 0:
        out = bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8))
        yield "Zero-width stego", out
        inv = bytes(x ^ 0xFF for x in out)
        if inv != out:
            yield "Zero-width stego (inverted)", inv


_L, _U = string.ascii_lowercase, string.ascii_uppercase
_CAESAR = {k: str.maketrans(_L + _U, _L[k:] + _L[:k] + _U[k:] + _U[:k]) for k in range(26)}
_ATBASH = str.maketrans(_L + _U, _L[::-1] + _U[::-1])
_ROT47 = str.maketrans(
    "".join(chr(c) for c in range(33, 127)),
    "".join(chr(33 + (c - 33 + 47) % 94) for c in range(33, 127)),
)


_ROT18 = str.maketrans(
    _L + _U + "0123456789",
    _L[13:] + _L[:13] + _U[13:] + _U[:13] + "5678901234",
)


def d_rot47(b: bytes):
    s = _text(b)
    if s:
        yield "ROT47", s.translate(_ROT47).encode()


def d_rot18(b: bytes):
    s = _text(b)
    if s and re.search(r"[A-Za-z]", s) and re.search(r"[0-9]", s):
        yield "ROT18", s.translate(_ROT18).encode()


def d_caesar(b: bytes):
    s = _text(b)
    if not s:
        return
    sample = s[:2048]
    if sum(1 for c in sample if c.isascii() and c.isalpha()) < 2:
        return
    full_is_sample = len(s) <= 2048
    scored = []
    hex_hits = []
    for k in range(1, 26):
        out_s = sample.translate(_CAESAR[(-k) % 26])
        sc = text_score(out_s.encode("utf-8"))
        chi, _ = _chi_lang(out_s)
        scored.append(((sc, -chi), k, out_s))
        if full_is_sample and len(out_s) >= 8 and len(out_s) % 2 == 0 and PURE_HEX_RE.fullmatch(out_s):
            hex_hits.append((k, out_s))
    scored.sort(reverse=True)
    emitted = set()
    for _, k, out_s in scored[:2]:
        emitted.add(k)
        full_out = out_s if full_is_sample else s.translate(_CAESAR[(-k) % 26])
        yield ("ROT13" if k == 13 else f"Caesar cipher (shift {k})"), full_out.encode("utf-8")
    for k, out_s in hex_hits:
        if k not in emitted:
            emitted.add(k)
            yield ("ROT13" if k == 13 else f"Caesar cipher (shift {k})"), out_s.encode("utf-8")
    if 13 not in emitted:
        yield "ROT13", s.translate(_CAESAR[13]).encode("utf-8")


def d_atbash(b: bytes):
    s = _text(b)
    if s and sum(1 for c in s if c.isascii() and c.isalpha()) >= 2:
        yield "Atbash", s.translate(_ATBASH).encode("utf-8")


def d_reverse(b: bytes):
    s = _text(b)
    if s and len(s) > 2:
        yield "Reversed text", s[::-1].encode("utf-8")


def _rail_fence_decode(s: str, rails: int) -> str:
    n = len(s)
    pattern: list[int] = []
    r, step = 0, 1
    for _ in range(n):
        pattern.append(r)
        if r == 0:
            step = 1
        elif r == rails - 1:
            step = -1
        r += step
    counts = [pattern.count(i) for i in range(rails)]
    rows, idx = [], 0
    for c in counts:
        rows.append(s[idx:idx + c])
        idx += c
    pos = [0] * rails
    out = []
    for r in pattern:
        out.append(rows[r][pos[r]])
        pos[r] += 1
    return "".join(out)


def _looks_like_structured_encoding(raw: bytes) -> bool:
    s = _text(raw)
    if not s or len(s) < 6:
        return False
    t = re.sub(r"\s+", "", s)
    if len(t) >= 8 and len(t) % 2 == 0 and re.fullmatch(r"[0-9a-fA-F]+", t):
        dec = bytes.fromhex(t)
        return _is_text(dec) or _is_magic(dec)
    if len(t) >= 8 and re.fullmatch(r"[A-Za-z0-9+/=_\-]+", t):
        try:
            std = t.replace("-", "+").replace("_", "/")
            std += "=" * (-len(std) % 4)
            dec = base64.b64decode(std, validate=True)
            if dec and (_is_text(dec) or _is_magic(dec) or FLAG_BYTES_RE.search(dec)):
                return True
        except Exception:
            pass
    if len(t) >= 8 and re.fullmatch(r"[A-Z2-7]+=*", t):
        try:
            dec = base64.b32decode(t + "=" * (-len(t) % 8))
            if dec and (_is_text(dec) or _is_magic(dec)):
                return True
        except Exception:
            pass
    if ESCAPE_RE.search(s):
        return True
    return False


def d_rail_fence_auto(b: bytes):
    if not _is_text(b):
        return
    try:
        s = b.decode("utf-8").strip("\r\n")
    except UnicodeDecodeError:
        return
    if not s or not (8 <= len(s) <= 2048) or "\n" in s or not re.search(r"[A-Za-z0-9]{4}", s):
        return
    best = None
    enc_hits = []
    for rails in range(2, min(9, len(s))):
        out_b = _rail_fence_decode(s, rails).encode("utf-8")
        sc = text_score(out_b)
        if sc >= MEANINGFUL and (best is None or sc > best[0]):
            best = (sc, rails, out_b)
        elif rails <= 6 and _looks_like_structured_encoding(out_b):
            enc_hits.append((rails, out_b))
    if best is not None:
        yield f"Rail Fence (rails={best[1]})", best[2]
    for rails, out_b in enc_hits[:2]:
        yield f"Rail Fence (rails={rails})", out_b


_XOR_TABLES = [bytes(i ^ k for i in range(256)) for k in range(256)]


def d_xor(b: bytes):
    if not 3 <= len(b) <= 4096:
        return
    all_ascii_printable = b.isascii() and len(b.translate(None, PRINTABLE_BYTES)) == 0
    best_text = None
    magic_hits = []
    enc_hits = []
    for k in range(1, 256):
        if k == 0x20 and all_ascii_printable:
            continue
        out = b.translate(_XOR_TABLES[k])
        if _is_magic(out):
            magic_hits.append((k, out))
            continue
        if len(out.translate(None, PRINTABLE_BYTES)) > 0.05 * len(out):
            continue
        if b"\r" in out and b"\r" in out.replace(b"\r\n", b""):
            continue
        sc = text_score(out)
        if sc >= MEANINGFUL and (best_text is None or sc > best_text[0]):
            best_text = (sc, k, out)
        elif len(enc_hits) < 2 and _looks_like_structured_encoding(out):
            enc_hits.append((k, out))
    if best_text:
        yield f"XOR (single-byte key 0x{best_text[1]:02x})", best_text[2]
    for k, out in magic_hits[:2]:
        yield f"XOR (single-byte key 0x{k:02x})", out
    for k, out in enc_hits[:2]:
        yield f"XOR (single-byte key 0x{k:02x})", out


# ─── v1.5.0 Yeni Kripto & Kodlama Kırıcıları ─────────────────────────────────

_B45_ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:"
_B45_MAP = {c: i for i, c in enumerate(_B45_ALPH)}


def d_base45(b: bytes):
    s = _text(b)
    if not s or len(s) < 5 or len(s) % 3 == 1:
        return
    if any(c not in _B45_MAP for c in s):
        return
    if not re.search(r"[0-9$%*+\-./:]", s):
        return
    out = bytearray()
    for i in range(0, len(s), 3):
        if i + 2 < len(s):
            v = _B45_MAP[s[i]] + _B45_MAP[s[i + 1]] * 45 + _B45_MAP[s[i + 2]] * 2025
            if v > 0xFFFF:
                return
            out.extend((v >> 8, v & 0xFF))
        else:
            v = _B45_MAP[s[i]] + _B45_MAP[s[i + 1]] * 45
            if v > 0xFF:
                return
            out.append(v)
    res = bytes(out)
    if _is_text(res) or _is_magic(res) or (len(s) >= 9 and len(res) >= 6 and re.search(r"[$%*+\-./:]", s)):
        yield "Base45", res


_B62_ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
_B62_MAP = {c: i for i, c in enumerate(_B62_ALPH)}


def d_base62(b: bytes):
    s = _text(b)
    if not s or not (6 <= len(s) <= 8192) or not s.isalnum() or not s.isascii() or s.isdigit():
        return
    n = 0
    for c in s:
        n = n * 62 + _B62_MAP[c]
    out = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b"\x00"
    if _is_text(out) or _is_magic(out):
        yield "Base62", out


_B91_ALPH = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789!#$%&()*+,./:;<=>?@[]^_`{|}~"'
_B91_MAP = {c: i for i, c in enumerate(_B91_ALPH)}


def d_base91(b: bytes):
    s = _text(b)
    if not s or not (6 <= len(s) <= 16384) or any(c not in _B91_MAP for c in s):
        return
    v = -1
    buf = bits = 0
    out = bytearray()
    for ch in s:
        c = _B91_MAP[ch]
        if v < 0:
            v = c
        else:
            v += c * 91
            buf |= v << bits
            bits += 13 if (v & 8191) > 88 else 14
            while bits > 7:
                out.append(buf & 255)
                buf >>= 8
                bits -= 8
            v = -1
    if v >= 0:
        out.append((buf | (v << bits)) & 255)
    res = bytes(out)
    if res and (_is_text(res) or _is_magic(res)):
        yield "Base91", res


def d_nato(b: bytes):
    s = _text(b)
    if not s:
        return
    parts = [p.strip(".,!?;:/").lower() for p in s.split() if p.strip(".,!?;:/")]
    if len(parts) < 3 or any(p not in _NATO_WORDS for p in parts):
        return
    yield "NATO Phonetic", "".join(_NATO_WORDS[p] for p in parts).encode("ascii")


_POLYBIUS_ALPH = "ABCDEFGHIKLMNOPQRSTUVWXYZ"


def d_polybius(b: bytes):
    s = _text(b)
    if not s:
        return
    t = re.sub(r"[\s,;/\-]+", "", s)
    if len(t) < 6 or len(t) % 2 or not re.fullmatch(r"[1-5]+", t):
        return
    out = []
    for i in range(0, len(t), 2):
        r, c = int(t[i]) - 1, int(t[i + 1]) - 1
        out.append(_POLYBIUS_ALPH[r * 5 + c])
    yield "Polybius Square", "".join(out).encode("ascii")


_TAP_ALPH = "ABCDEFGHIJLMNOPQRSTUVWXYZ"


def d_tap_code(b: bytes):
    s = _text(b)
    if not s or not re.fullmatch(r"[.\s/|]+", s) or "." not in s:
        return
    groups = [g.strip() for g in re.split(r"\s*[/|]\s*|\s{2,}", s) if g.strip()]
    out = []
    for g in groups:
        pair = g.split()
        if len(pair) != 2 or not (1 <= len(pair[0]) <= 5 and 1 <= len(pair[1]) <= 5):
            return
        if not (set(pair[0]) == {"."} and set(pair[1]) == {"."}):
            return
        out.append(_TAP_ALPH[(len(pair[0]) - 1) * 5 + (len(pair[1]) - 1)])
    if len(out) >= 3:
        yield "Tap Code", "".join(out).encode("ascii")


_BRAILLE_MAP = {
    "⠁": "a", "⠃": "b", "⠉": "c", "⠙": "d", "⠑": "e", "⠋": "f", "⠛": "g", "⠓": "h",
    "⠊": "i", "⠚": "j", "⠅": "k", "⠇": "l", "⠍": "m", "⠝": "n", "⠕": "o", "⠏": "p",
    "⠟": "q", "⠗": "r", "⠎": "s", "⠞": "t", "⠥": "u", "⠧": "v", "⠺": "w", "⠭": "x",
    "⠽": "y", "⠵": "z", "⠀": " ", " ": " ", "⠲": ".", "⠂": ",", "⠖": "!", "⠦": "?",
}


def d_braille(b: bytes):
    try:
        s = b.decode("utf-8").strip()
    except UnicodeDecodeError:
        return
    if not any("\u2800" <= c <= "\u283f" for c in s):
        return
    out, num_mode = [], False
    digits = "jabcdefghi"
    for ch in s:
        if ch == "⠼":
            num_mode = True
            continue
        if ch in (" ", "⠀"):
            num_mode = False
            out.append(" ")
            continue
        mapped = _BRAILLE_MAP.get(ch)
        if mapped is None:
            out.append(ch)
        elif num_mode and mapped in digits:
            out.append(str(digits.index(mapped)))
        else:
            num_mode = False
            out.append(mapped)
    res = "".join(out).strip()
    if res and res != s:
        yield "Braille", res.encode("utf-8")


def d_whitespace_stego(b: bytes):
    if b" " not in b or b"\t" not in b or len(b) > 262144:
        return
    try:
        s = b.decode("utf-8")
    except UnicodeDecodeError:
        return
    if re.fullmatch(r"[ \t\r\n]+", s):
        stream = "".join(c for c in s if c in " \t")
    else:
        stream = "".join(
            re.findall(r"[ \t]+$", line)[0]
            for line in s.splitlines()
            if re.search(r"[ \t]+$", line)
        )
    if len(stream) < 16 or len(stream) > 65536 or len(stream) % 8 != 0:
        return
    for lbl, zero_ch in (
        ("Whitespace stego (space=0,tab=1)", " "),
        ("Whitespace stego (tab=0,space=1)", "\t"),
    ):
        bits = "".join("0" if c == zero_ch else "1" for c in stream)
        out = bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8))
        if _is_text(out) or _is_magic(out):
            yield lbl, out


_AFF_L = "abcdefghijklmnopqrstuvwxyz"
_AFF_U = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
_AFFINE_TABLES = []
for _aa in (3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25):
    _ainv = pow(_aa, -1, 26)
    for _bb in range(26):
        _dec_l = "".join(chr((_ainv * (i - _bb)) % 26 + 97) for i in range(26))
        _AFFINE_TABLES.append((_aa, _bb, str.maketrans(_AFF_L + _AFF_U, _dec_l + _dec_l.upper())))


def d_affine_auto(b: bytes):
    s = _text(b)
    if not s:
        return
    sample = s[:1024]
    if _looks_like_encoded_token(sample):
        return
    letters = [c.lower() for c in sample if c.isascii() and c.isalpha()]
    non_ws = sum(1 for c in sample if not c.isspace())
    if len(letters) < 8 or len(set(letters)) < 4 or (non_ws and len(letters) / non_ws < 0.55):
        return
    best = None
    for a, b_sh, tbl in _AFFINE_TABLES:
        out_b = sample.translate(tbl).encode("utf-8")
        sc = text_score(out_b)
        if sc >= MEANINGFUL and (best is None or sc > best[0]):
            best = (sc, a, b_sh, tbl)
    if best:
        full_b = s.translate(best[3]).encode("utf-8")
        if len(s) <= 1024 or text_score(full_b) >= MEANINGFUL:
            yield f"Affine cipher (a={best[1]}, b={best[2]})", full_b


_XOR_BYTE_SCORE = [-20.0] * 256
_XOR_BYTE_SCORE[32] = 13.0
for _c in (9, 10, 13):
    _XOR_BYTE_SCORE[_c] = 1.0
for _i in range(26):
    _w = 0.5 * (_EN_FREQ[_i] + _TR_FREQ[_i]) * 100.0
    _XOR_BYTE_SCORE[97 + _i] = _w
    _XOR_BYTE_SCORE[65 + _i] = _w * 0.72
for _c in range(48, 58):
    _XOR_BYTE_SCORE[_c] = 1.5
for _c in b".,?'-_:;{}()/":
    _XOR_BYTE_SCORE[_c] = 0.4
for _c in b'!"':
    _XOR_BYTE_SCORE[_c] = -1.0
for _c in b"~^`|@#$%&*+<>=\\[]":
    _XOR_BYTE_SCORE[_c] = -4.0


def _xor_col_score(col: bytes) -> float:
    n = len(col)
    if not n or len(col.translate(None, PRINTABLE_BYTES)) > 0.05 * n:
        return -1e9
    tbl = _XOR_BYTE_SCORE
    return sum(tbl[c] for c in col) / n


def _canonical_bytes(kb: bytes) -> bytes:
    n = len(kb)
    for p in range(1, n // 2 + 1):
        if n % p == 0 and kb[:p] * (n // p) == kb:
            return kb[:p]
    return kb


def d_repeating_xor_auto(b: bytes):
    n = len(b)
    if not (18 <= n <= 4096):
        return
    max_k = min(16, n // 4)
    dists = []
    for k in range(2, max_k + 1):
        blocks = [b[i * k:(i + 1) * k] for i in range(min(12, n // k))]
        if len(blocks) < 2:
            continue
        tot = pairs = 0
        for i in range(len(blocks) - 1):
            bi = blocks[i]
            for j in range(i + 1, len(blocks)):
                tot += sum((x ^ y).bit_count() for x, y in zip(bi, blocks[j]))
                pairs += 1
        dists.append((tot / (pairs * k), k))
    dists.sort()
    cand_ks: list[int] = []
    for _, k in dists[:8]:
        if k not in cand_ks:
            cand_ks.append(k)
    for _, k in dists[:4]:
        for d in range(2, k // 2 + 1):
            if k % d == 0 and d not in cand_ks:
                cand_ks.append(d)
    for k in range(2, min(9, max_k + 1)):
        if k not in cand_ks:
            cand_ks.append(k)
    best = None
    for k in cand_ks:
        key_bytes = bytearray()
        valid = True
        for pos in range(k):
            col = b[pos::k]
            best_kb, best_sc = 0, -1e9
            for kb in range(256):
                sc = _xor_col_score(col.translate(_XOR_TABLES[kb]))
                if sc > best_sc:
                    best_sc, best_kb = sc, kb
            if best_sc < 0.5:
                valid = False
                break
            key_bytes.append(best_kb)
        if not valid:
            continue
        kb_canon = _canonical_bytes(bytes(key_bytes))
        if len(kb_canon) < 2:
            continue
        out = bytes(b[i] ^ kb_canon[i % len(kb_canon)] for i in range(n))
        sc = text_score(out)
        if sc < 0.65:
            continue
        if sc < 0.85:
            out_s = out.decode("utf-8", "ignore")
            if _vig_quick_score(out_s) < 0.42:
                continue
        rank = (round(sc, 3), -len(kb_canon))
        if best is None or rank > best[0]:
            best = (rank, kb_canon, out)
    if best:
        kb = best[1]
        k_str = kb.decode("ascii") if kb.isascii() and all(32 <= x <= 126 for x in kb) else f"0x{kb.hex()}"
        yield f"Repeating-Key XOR (auto-cracked key='{k_str}')", best[2]


# ─── Keyless Vigenère Cracker ────────────────────────────────────────────────

def _ic(seq: list[int]) -> float:
    n = len(seq)
    if n < 2:
        return 0.0
    counts = [0] * 26
    for x in seq:
        counts[x] += 1
    return sum(c * (c - 1) for c in counts) / (n * (n - 1))


def _canonical_key(k: str) -> str:
    n = len(k)
    for p in range(1, n // 2 + 1):
        if n % p == 0 and k[:p] * (n // p) == k:
            return k[:p]
    return k


def _vig_apply(s: str, shifts: list[int]) -> str:
    klen = len(shifts)
    out: list[str] = []
    ki = 0
    for ch in s:
        if "a" <= ch <= "z":
            out.append(chr((ord(ch) - 97 - shifts[ki % klen]) % 26 + 97))
            ki += 1
        elif "A" <= ch <= "Z":
            out.append(chr((ord(ch) - 65 - shifts[ki % klen]) % 26 + 65))
            ki += 1
        else:
            out.append(ch)
    return "".join(out)


def _vig_quick_score(s: str) -> float:
    toks = WORD_RE.findall(s.lower())
    if not toks:
        return 0.0
    total = sum(map(len, toks))
    w_hit = sum(len(t) for t in toks if t in WORDS or (_SYS_WORDS and t in _SYS_WORDS))
    bg_tot = en_hit = tr_hit = 0
    for t in toks:
        for i in range(len(t) - 1):
            bg = t[i:i + 2]
            bg_tot += 1
            if bg in _EN_BIGRAMS:
                en_hit += 1
            if bg in _TR_BIGRAMS:
                tr_hit += 1
    return (w_hit / max(total, 1)) * 0.7 + (max(en_hit, tr_hit) / max(bg_tot, 1)) * 0.3


def d_vigenere_auto(b: bytes):
    s = _text(b)
    if not s or len(s) > 16384 or _looks_like_encoded_token(s):
        return
    sample = s[:512]
    alpha = [ord(c.lower()) - 97 for c in sample if "a" <= c.lower() <= "z"]
    non_ws = sum(1 for c in sample if not c.isspace())
    n = len(alpha)
    if n < 12 or (non_ws and n / non_ws < 0.65) or _ic(alpha) >= 0.074:
        return
    max_k = min(16, n // 6) if n >= 100 else min(8, n // 6)
    if max_k < 2:
        return
    if n < 100:
        cand_klens = list(range(2, max_k + 1))
    else:
        klens = sorted(
            ((sum(_ic(alpha[i::k]) for i in range(k)) / k, k) for k in range(2, max_k + 1)),
            reverse=True,
        )
        cand_klens = [k for ic_v, k in klens[:4] if ic_v >= 0.048]
        if not cand_klens:
            return

    seeds: list[tuple[tuple[float, float], int, list[int]]] = []
    for klen in cand_klens:
        for freq in (_EN_FREQ, _TR_FREQ):
            shifts: list[int] = []
            total_chi = 0.0
            for pos in range(klen):
                col = alpha[pos::klen]
                cn = len(col)
                best_s, best_chi = 0, 1e9
                for sh in range(26):
                    counts = [0] * 26
                    for v in col:
                        counts[(v - sh) % 26] += 1
                    chi = sum((counts[i] - cn * freq[i]) ** 2 / (cn * freq[i]) for i in range(26))
                    if chi < best_chi:
                        best_chi, best_s = chi, sh
                shifts.append(best_s)
                total_chi += best_chi
            q = _vig_quick_score(_vig_apply(sample, shifts))
            seeds.append(((round(q, 3), -total_chi), klen, shifts))
    by_q = sorted(seeds, reverse=True)
    by_chi = sorted(seeds, key=lambda x: -x[0][1])
    selected = []
    seen_s = set()
    for it in by_chi[:4] + by_q[:4]:
        sig = (it[1], tuple(it[2]))
        if sig not in seen_s:
            seen_s.add(sig)
            selected.append(it)

    best_overall = None
    for _, klen, shifts in selected:
        shifts = list(shifts)
        cur_sc = _vig_quick_score(_vig_apply(sample, shifts))
        for _ in range(3):
            changed = False
            for pos in range(klen):
                orig = shifts[pos]
                best_sh, best_sc = orig, cur_sc
                for sh in range(26):
                    if sh == orig:
                        continue
                    shifts[pos] = sh
                    sc = _vig_quick_score(_vig_apply(sample, shifts))
                    if sc > best_sc:
                        best_sc, best_sh = sc, sh
                if best_sh != orig:
                    changed = True
                shifts[pos] = best_sh
                cur_sc = best_sc
            if not changed:
                break
        dec_s = _vig_apply(s, shifts)
        if n < 36 and _dict_word_ratio(dec_s) < 0.55:
            continue
        dec_b = dec_s.encode("utf-8")
        full_sc = text_score(dec_b)
        if full_sc >= 0.45:
            kstr = _canonical_key("".join(chr(x + 97) for x in shifts))
            if n < 80 and len(kstr) >= 4 and full_sc < 0.85:
                toks = WORD_RE.findall(dec_s.lower())
                w_tot = sum(map(len, toks))
                w_hit = sum(len(t) for t in toks if t in WORDS or (_SYS_WORDS and t in _SYS_WORDS))
                if w_hit / max(w_tot, 1) < 0.45:
                    continue
            rank = (round(full_sc, 3), -len(kstr))
            if best_overall is None or rank > best_overall[0]:
                best_overall = (rank, kstr, dec_b)

    if best_overall:
        _, kstr, dec_b = best_overall
        yield f"Vigenère (auto-cracked key='{kstr}')", dec_b


# ─── Keyed Decoders ──────────────────────────────────────────────────────────

def _alpha_key(key: str) -> list[int]:
    return [ord(c) - 97 for c in key.lower() if "a" <= c <= "z"]


def dk_vigenere(b: bytes, key: str):
    s = _text(b)
    ks = _alpha_key(key)
    if s and ks and re.search(r"[A-Za-z]", s):
        yield f"Vigenère (key='{key}')", _vig_apply(s, ks).encode("utf-8")


def dk_beaufort(b: bytes, key: str):
    s = _text(b)
    ks = _alpha_key(key)
    if not s or not ks or not re.search(r"[A-Za-z]", s):
        return
    out, ki, klen = [], 0, len(ks)
    for ch in s:
        if "a" <= ch <= "z":
            out.append(chr((ks[ki % klen] - (ord(ch) - 97)) % 26 + 97))
            ki += 1
        elif "A" <= ch <= "Z":
            out.append(chr((ks[ki % klen] - (ord(ch) - 65)) % 26 + 65))
            ki += 1
        else:
            out.append(ch)
    yield f"Beaufort (key='{key}')", "".join(out).encode("utf-8")


def dk_autokey(b: bytes, key: str):
    s = _text(b)
    ks = _alpha_key(key)
    if not s or not ks or not re.search(r"[A-Za-z]", s):
        return
    stream, out, ki = list(ks), [], 0
    for ch in s:
        if "a" <= ch <= "z":
            p = (ord(ch) - 97 - stream[ki]) % 26
            out.append(chr(p + 97))
            stream.append(p)
            ki += 1
        elif "A" <= ch <= "Z":
            p = (ord(ch) - 65 - stream[ki]) % 26
            out.append(chr(p + 65))
            stream.append(p)
            ki += 1
        else:
            out.append(ch)
    yield f"Autokey Vigenère (key='{key}')", "".join(out).encode("utf-8")


def dk_xor(b: bytes, key: str):
    if not b or not key:
        return
    kb = key.encode("utf-8")
    klen = len(kb)
    yield f"Repeating-Key XOR (key='{key}')", bytes(b[i] ^ kb[i % klen] for i in range(len(b)))
    hk = re.sub(r"(?i)^0x", "", key.strip())
    if len(hk) >= 2 and len(hk) % 2 == 0 and re.fullmatch(r"[0-9a-fA-F]+", hk):
        hkb = bytes.fromhex(hk)
        if hkb != kb:
            yield f"Repeating-Key XOR (hex key=0x{hk})", bytes(b[i] ^ hkb[i % len(hkb)] for i in range(len(b)))


def dk_rc4(b: bytes, key: str):
    if not b or not key:
        return
    kb = key.encode("utf-8")
    s_box = list(range(256))
    j, klen = 0, len(kb)
    for i in range(256):
        j = (j + s_box[i] + kb[i % klen]) & 255
        s_box[i], s_box[j] = s_box[j], s_box[i]
    i = j = 0
    out = bytearray(len(b))
    for idx, byte in enumerate(b):
        i = (i + 1) & 255
        j = (j + s_box[i]) & 255
        s_box[i], s_box[j] = s_box[j], s_box[i]
        out[idx] = byte ^ s_box[(s_box[i] + s_box[j]) & 255]
    yield f"RC4 (key='{key}')", bytes(out)


def dk_rail_fence(b: bytes, key: str):
    s = _text(b)
    if s and key.isdigit() and 2 <= int(key) < len(s):
        yield f"Rail Fence (rails={int(key)})", _rail_fence_decode(s, int(key)).encode("utf-8")


def dk_caesar(b: bytes, key: str):
    s = _text(b)
    if s and re.fullmatch(r"[+-]?\d+", key) and re.search(r"[A-Za-z]", s):
        sh = int(key) % 26
        if sh:
            yield f"Caesar cipher (shift {sh})", s.translate(_CAESAR[(-sh) % 26]).encode("utf-8")


DECODERS = [
    (d_compress, ""), (d_jwt, ""), (d_zerowidth, ""), (d_whitespace_stego, ""),
    (d_nato, ""), (d_braille, ""), (d_base64, ""), (d_base32, ""),
    (d_base58, ""), (d_base85, ""), (d_base45, ""), (d_base62, ""), (d_base91, ""),
    (d_hex, ""), (d_binary, ""), (d_brainfuck, ""), (d_big_decimal, ""), (d_decimal, ""),
    (d_octal, ""), (d_url, ""), (d_html, ""), (d_unicode, ""), (d_qp, ""), (d_uu, ""),
    (d_tap_code, ""), (d_morse, ""), (d_polybius, ""), (d_bacon, ""),
    (d_caesar, "caesar"), (d_rot47, "rot47"), (d_rot18, "rot18"), (d_atbash, "atbash"),
    (d_reverse, "reverse"), (d_rail_fence_auto, "rail"), (d_affine_auto, "affine"),
    (d_xor, "xor"), (d_repeating_xor_auto, "rep_xor"), (d_vigenere_auto, "vigenere"),
]
BINARY_OK = {d_compress, d_xor, d_repeating_xor_auto, d_zerowidth, d_whitespace_stego}

KEYED_DECODERS = [
    (dk_vigenere, "k_vig", False),
    (dk_xor, "k_xor", True),
    (dk_rc4, "k_rc4", True),
    (dk_beaufort, "k_beau", False),
    (dk_autokey, "k_auto", False),
    (dk_rail_fence, "k_rail", False),
    (dk_caesar, "k_caesar", False),
]


# ─── Multi-layer BFS solver ──────────────────────────────────────────────────

@dataclass
class Node:
    data: bytes
    chain: tuple[str, ...]
    fam: str
    prio: int
    score: float
    text_ok: bool
    classical: int = 0
    used_key: bool = False
    no_vig: bool = False


@dataclass
class Result:
    data: bytes
    chain: tuple[str, ...]
    score: float
    confident: bool


def _is_text(data: bytes) -> bool:
    if not data:
        return False
    if data.isascii():
        return len(data.translate(None, PRINTABLE_BYTES)) <= 0.05 * len(data)
    try:
        return _printable_ratio(data.decode("utf-8")) >= 0.95
    except UnicodeDecodeError:
        return False


def _candidates(node: Node, key: str | None, deadline: float | None = None):
    if key is not None:
        for prio, (fn, fam, bin_ok) in enumerate(KEYED_DECODERS):
            if deadline is not None and time.monotonic() > deadline:
                return
            if fam == node.fam or node.classical >= MAX_CLASSICAL:
                continue
            if not node.text_ok and not bin_ok:
                continue
            for label, out in fn(node.data, key):
                yield label, fam, out, prio, True
    offset = len(KEYED_DECODERS) if key is not None else 0
    for prio, (fn, fam) in enumerate(DECODERS):
        if deadline is not None and time.monotonic() > deadline:
            return
        if fam and (fam == node.fam or node.classical >= MAX_CLASSICAL):
            continue
        if not node.text_ok and fn not in BINARY_OK:
            continue
        if fn in (d_xor, d_repeating_xor_auto) and (node.fam != "" or node.classical >= MAX_CLASSICAL or node.score >= MEANINGFUL):
            continue
        if fn is d_repeating_xor_auto and key is not None:
            continue
        if fn is d_rail_fence_auto and node.fam == "k_rail":
            continue
        if fn is d_vigenere_auto and (key is not None or node.no_vig or node.classical > 2):
            continue
        for label, out in fn(node.data):
            yield label, fam, out, prio + offset, False


def _unwrap_flag_inner(res: Result, deadline: float) -> Result:
    if not res.confident or len(res.data) > 4096 or b"{" not in res.data:
        return res
    try:
        s = res.data.decode("utf-8")
    except UnicodeDecodeError:
        return res
    m = FLAG_RE.search(s)
    if not m or "{" not in m.group(0) or "}" not in m.group(0):
        return res
    full_flag = m.group(0)
    orig_q = _flag_inner_quality(full_flag)
    if orig_q >= 0.45:
        return res
    prefix, rest = full_flag.split("{", 1)
    inner = rest.rsplit("}", 1)[0]
    if len(inner) < 6:
        return res
    rem = deadline - time.monotonic()
    if rem < 0.08:
        return res
    sub = solve(
        inner.encode("utf-8"),
        deadline=min(deadline, time.monotonic() + min(0.28, rem)),
        max_depth=2,
        timeout=min(0.28, rem),
        _allow_unwrap=False,
        _beam=60,
    )
    if not sub or not sub.chain or not _is_text(sub.data):
        return res
    dec_inner = sub.data.decode("utf-8", "ignore").strip()
    if not dec_inner or "\n" in dec_inner:
        return res
    if FLAG_RE.search(dec_inner):
        if not sub.confident:
            return res
        new_flag = dec_inner
    else:
        new_flag = f"{prefix}{{{dec_inner}}}"
        new_q = _flag_inner_quality(new_flag)
        orig_dr = _dict_word_ratio(inner)
        new_dr = _dict_word_ratio(dec_inner)
        is_classical_unwrap = any(
            any(k in step for k in ("Caesar", "ROT", "Atbash", "Vigenère", "Affine", "Rail Fence", "Reversed"))
            for step in sub.chain
        )
        if is_classical_unwrap and (new_dr < 0.65 or new_dr <= orig_dr + 0.25):
            return res
        if sub.confident and sub.score >= 0.65:
            if new_q <= orig_q + 0.15 or (new_dr < 0.50 and new_dr <= orig_dr):
                return res
        elif not (sub.score >= 0.30 and new_q >= 0.50 and new_q > orig_q + 0.30 and new_dr >= 0.50 and re.fullmatch(r"[ -~]{4,128}", dec_inner)):
            return res
    new_s = s[:m.start()] + new_flag + s[m.end():]
    new_chain = res.chain + (f"Inner flag ({' -> '.join(sub.chain)})",)
    return Result(new_s.encode("utf-8"), new_chain, max(res.score, _flag_score(new_flag)), True)


def solve(
    raw: bytes,
    key: str | None = None,
    deadline: float | None = None,
    max_depth: int = MAX_DEPTH,
    timeout: float = TIMEOUT,
    _allow_unwrap: bool = True,
    _beam: int = BEAM,
) -> Result | None:
    if deadline is None:
        deadline = time.monotonic() + timeout
    root = text_score(raw)
    if key is None and root >= MEANINGFUL:
        res0 = Result(raw, (), root, True)
        return _unwrap_flag_inner(res0, deadline) if _allow_unwrap else res0

    def _seen_sig(b: bytes):
        return b if len(b) <= 256 else (len(b), hashlib.blake2b(b, digest_size=16).digest())

    seen = {_seen_sig(raw)}
    frontier = [Node(raw, (), "", 0, root, _is_text(raw))]
    fallback: tuple[tuple, Result] | None = None

    for _ in range(max_depth):
        found: list[tuple[tuple, Result]] = []
        nxt: list[Node] = []
        for node in frontier:
            if time.monotonic() > deadline:
                break
            for label, fam, out, prio, is_keyed in _candidates(node, key, deadline):
                if not out:
                    continue
                sig = _seen_sig(out)
                if sig in seen:
                    continue
                seen.add(sig)
                chain = node.chain + (label,)
                total_prio = node.prio + prio
                sc = text_score(out)
                text_ok = _is_text(out)
                used_key = node.used_key or is_keyed

                if sc >= MEANINGFUL:
                    cand_res = Result(out, chain, sc, True)
                    if _allow_unwrap and sc >= 0.86 and b"{" in out:
                        cand_res = _unwrap_flag_inner(cand_res, deadline)
                        sc = cand_res.score
                    rank = (1 if (key is not None and used_key) else 0, round(sc, 3), -total_prio)
                    found.append((rank, cand_res))
                    continue

                classical = node.classical + (1 if fam else 0)
                no_vig = node.no_vig or (fam not in ("", "reverse", "atbash"))

                allow_fb = False
                if text_ok:
                    if classical == 0 or (key is not None and used_key):
                        allow_fb = True
                    elif sc >= 0.52 and _dict_word_ratio(out.decode("utf-8", "ignore")) >= 0.50:
                        allow_fb = True
                if allow_fb:
                    fb_key = (
                        1 if (key is not None and used_key) else 0,
                        1 if classical == 0 else 0,
                        round(sc, 3), -classical, -len(chain), -total_prio,
                    )
                    if fallback is None or fb_key > fallback[0]:
                        fallback = (fb_key, Result(out, chain, sc, False))

                if (
                    text_ok
                    or _is_magic(out)
                    or (fam == "" and 4 <= len(out) <= 4096)
                    or (is_keyed and 4 <= len(out) <= 4096)
                ):
                    nxt.append(Node(out, chain, fam, total_prio, sc, text_ok, classical, used_key, no_vig))

        if found:
            return max(found, key=lambda f: f[0])[1]
        if not nxt or time.monotonic() > deadline:
            break
        nxt.sort(key=lambda n: (n.classical > 0, -n.score, not n.used_key, n.fam != "", n.prio))
        det_text = [n for n in nxt if n.text_ok and n.classical == 0][:min(120, _beam)]
        cls_text = [n for n in nxt if n.text_ok and n.classical > 0][:min(36, _beam)]
        bin_nodes = [n for n in nxt if not n.text_ok][:min(MAX_BINARY_NODES, _beam)]
        frontier = det_text + cls_text + bin_nodes

    return fallback[1] if fallback else None


# ─── Image Steganography, Metadata & Carving Engine ──────────────────────────

_BOILERPLATE_META = re.compile(
    r"(?i)^(?:"
    r"adobe.*|gimp.*|paint\.net.*|photoshop.*|lightroom.*|pillow.*|pil|matplotlib.*|ffmpeg.*|"
    r"lavc.*|lavf.*|imagemagick.*|graphicsmagick.*|libpng.*|libjpeg.*|ijg.*|canon.*|nikon.*|"
    r"sony.*|apple.*|samsung.*|google.*|iphone.*|pixel.*|srgb.*|iec61966.*|icc.*|exif.*|jfif.*|"
    r"http://ns\.adobe\.com.*|http://purl\.org.*|http://www\.w3\.org.*|created with .*|"
    r"generated by .*|exported from .*|xmp.*|uuid:.*|none|unknown|normal|standard|inkscape.*|"
    r"blender.*|canva.*|figma.*|mac os.*|windows.*|linux.*|default|untitled|"
    r"gnome-screenshot.*|xfce4-screenshooter.*|spectacle.*|flameshot.*|scrot.*|maim.*|grim.*|"
    r"shutter.*|ksnip.*|screenshot.*|snipping tool.*|krita.*|darktable.*|shotwell.*|"
    r"(?:mon|tue|wed|thu|fri|sat|sun)\s+\d{1,2}\s+(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)\s+\d{4}.*|"
    r"\d+(?:[.,:/\-]\d+)*|20\d{2}[:\-]\d{2}[:\-]\d{2}.*"
    r")$"
)

_STANDARD_PNG_CHUNKS = {
    b"IHDR", b"PLTE", b"IDAT", b"IEND", b"tRNS", b"cHRM", b"gAMA", b"iCCP", b"sBIT",
    b"sRGB", b"tEXt", b"zTXt", b"iTXt", b"bKGD", b"hIST", b"pHYs", b"sPLT", b"tIME",
    b"eXIf", b"cICP", b"mDCv", b"cLLi", b"acTL", b"fcTL", b"fdAT",
}

_B64_FLAG_PREFIX_RE = re.compile(
    rb"(?:ZmxhZ3|RkxBR3|VEhNe|VGhNe|dGhte|VFJZSEFDS01Fe|SFRCe|aHRie|Y3J5cHRve|cGljb0NURns|Q1RGe|Y3Rme)[A-Za-z0-9+/=]{6,160}"
)
_HEX_FLAG_PREFIX_RE = re.compile(
    rb"(?i)(?:666c61677b|464c41477b|54484d7b|74686d7b|5452594841434b4d457b|4854427b|63727970746f7b|7069636f4354467b)[0-9a-f]{6,300}"
)


def _repair_corrupted_image(data: bytes) -> tuple[str, bytes, str] | None:
    """Detect and repair common CTF-corrupted PNG/JPEG/GIF magic headers."""
    n = len(data)
    if n < 24:
        return None
    if not data.startswith(b"\x89PNG\r\n\x1a\n") and n >= 33 and b"IEND" in data:
        if data[4:8] == b"\r\n\x1a\n" and b"IHDR" in data[8:24]:
            return "PNG", b"\x89PNG" + data[4:], f"{data[:4].hex()} -> 89504e47"
        ihdr = data.find(b"IHDR", 0, 32)
        if ihdr >= 4:
            return "PNG", b"\x89PNG\r\n\x1a\n" + data[ihdr - 4:], f"{data[:8].hex()} -> 89504e470d0a1a0a"
    if not data.startswith(b"\xff\xd8\xff") and n >= 32 and b"\xff\xd9" in data:
        if data[6:11] == b"JFIF\x00" or data[6:12] == b"Exif\x00\x00":
            return "JPEG", b"\xff\xd8\xff" + data[3:], f"{data[:3].hex()} -> ffd8ff"
    if not data.startswith((b"GIF87a", b"GIF89a")) and data[3:6] in (b"87a", b"89a") and data.endswith(b"\x3b"):
        return "GIF", b"GIF" + data[3:], f"{data[:3].hex()} -> 474946"
    return None


def detect_binary_type(data: bytes) -> str | None:
    if len(data) < 16:
        return None
    if data.startswith(b"\x7fELF"):
        return "ELF"
    if data.startswith(b"MZ") and b"PE\x00\x00" in data[:1024]:
        return "PE"
    if data[:4] in (b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe", b"\xcf\xfa\xed\xfe"):
        return "Mach-O"
    if data[:4] in (b"\xd4\xc3\xb2\xa1", b"\xa1\xb2\xc3\xd4", b"\x4d\x3c\xb2\xa1", b"\xa1\xb2\x3c\x4d"):
        return "PCAP"
    if data[:4] == b"\x0a\x0d\x0d\x0a":
        return "PCAPNG"
    return None


def _run_ocr_on_bytes(img_bytes: bytes, ext: str = ".png") -> bytes | None:
    tess = shutil.which("tesseract")
    if not tess:
        return None
    try:
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, f"ocr{ext}")
            with open(p, "wb") as fp:
                fp.write(img_bytes)
            proc = subprocess.run(
                [tess, p, "stdout", "--psm", "6"],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                timeout=6,
            )
            if proc.returncode == 0:
                txt = proc.stdout.strip()
                if txt:
                    return txt
    except Exception:
        pass
    return None


def detect_image_type(data: bytes) -> str | None:
    if len(data) < 12:
        return None
    if data.startswith(b"\x89PNG\r\n\x1a\n"):
        return "PNG"
    if data.startswith(b"\xff\xd8\xff"):
        return "JPEG"
    if data.startswith((b"GIF87a", b"GIF89a")):
        return "GIF"
    if data.startswith(b"BM") and len(data) >= 54:
        return "BMP"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "WEBP"
    if data[:4] in (b"II*\x00", b"MM\x00*"):
        return "TIFF"
    head = data[:512].lstrip()
    if head.startswith((b"<svg", b"<?xml")) and b"<svg" in data[:2048].lower():
        return "SVG"
    return None


def _paeth(a: int, b: int, c: int) -> int:
    p = a + b - c
    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    return b if pb <= pc else c


def _repair_png_ihdr_height(data: bytes, new_height: int) -> bytes | None:
    pos = 8
    if pos + 25 > len(data) or data[pos + 4:pos + 8] != b"IHDR":
        return None
    length = struct.unpack_from(">I", data, pos)[0]
    if length < 13 or pos + 12 + length > len(data):
        return None
    ihdr = bytearray(data[pos + 8:pos + 8 + length])
    ihdr[4:8] = struct.pack(">I", new_height)
    new_crc = zlib.crc32(b"IHDR" + bytes(ihdr)) & 0xFFFFFFFF
    return data[:pos + 8] + bytes(ihdr) + struct.pack(">I", new_crc) + data[pos + 12 + length:]


def _png_decode_pixels(data: bytes) -> tuple[bytes, int, int, int, int, list[str], bytes] | None:
    pos = 8
    width = height = bit_depth = color_type = interlace = 0
    idat = bytearray()
    anomalies: list[str] = []
    while pos + 8 <= len(data):
        length, ctype = struct.unpack(">I4s", data[pos:pos + 8])
        if pos + 12 + length > len(data):
            break
        cdata = data[pos + 8:pos + 8 + length]
        stored_crc = struct.unpack(">I", data[pos + 8 + length:pos + 12 + length])[0]
        pos += 12 + length
        if ctype == b"IHDR" and len(cdata) >= 13:
            calc_crc = zlib.crc32(ctype + cdata) & 0xFFFFFFFF
            width, height, bit_depth, color_type, comp, filt, interlace = struct.unpack(">IIBBBBB", cdata[:13])
            if calc_crc != stored_crc:
                anomalies.append(
                    f"PNG IHDR CRC mismatch (stored 0x{stored_crc:08x} != calc 0x{calc_crc:08x}) — "
                    f"image dimensions ({width}x{height}) may have been tampered to hide bottom rows!"
                )
            if bit_depth != 8 or comp != 0 or filt != 0 or interlace != 0:
                return None
            if width * height > 4_000_000:
                return None
        elif ctype == b"IDAT":
            idat.extend(cdata)
        elif ctype == b"IEND":
            break
    bpp = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(color_type)
    if not bpp or not width or not height or not idat:
        return None
    try:
        dec = zlib.decompressobj()
        raw = dec.decompress(bytes(idat), 32 * 1024 * 1024)
        unused_tail = dec.unused_data
    except Exception:
        return None
    stride = width * bpp
    expected_bytes = height * (stride + 1)
    actual_rows = len(raw) // (stride + 1)
    if actual_rows > height:
        extra_rows = actual_rows - height
        anomalies.append(
            f"PNG IDAT contains ~{extra_rows} extra hidden row(s) beyond declared height={height}!"
        )
    if len(raw) < expected_bytes:
        return None

    if actual_rows > height:
        max_rows = min(actual_rows, 4096)
    else:
        max_rows = min(height, max(1, (65536 // max(stride, 1)) + 2))
    out = bytearray()
    prev = bytearray(stride)
    idx = 0
    for _ in range(max_rows):
        ftype = raw[idx]
        idx += 1
        row = bytearray(raw[idx:idx + stride])
        idx += stride
        if ftype == 1:
            for i in range(bpp, stride):
                row[i] = (row[i] + row[i - bpp]) & 255
        elif ftype == 2:
            for i in range(stride):
                row[i] = (row[i] + prev[i]) & 255
        elif ftype == 3:
            for i in range(stride):
                a = row[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + ((a + prev[i]) >> 1)) & 255
        elif ftype == 4:
            for i in range(stride):
                a = row[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + _paeth(a, b, c)) & 255
        elif ftype != 0:
            return None
        out.extend(row)
        prev = row
    return bytes(out), width, max_rows, height, bpp, anomalies, unused_tail


def _pack_lsb_bytes(ch_bytes: bytes, bits_per_ch: int = 1, msb_first: bool = True, max_bytes: int = 2048) -> bytes:
    if bits_per_ch == 1:
        need = min(len(ch_bytes), max_bytes * 8)
        if need < 48:
            return b""
        out = bytearray(need // 8)
        if msb_first:
            for j in range(len(out)):
                i = j * 8
                out[j] = (
                    ((ch_bytes[i] & 1) << 7) | ((ch_bytes[i + 1] & 1) << 6)
                    | ((ch_bytes[i + 2] & 1) << 5) | ((ch_bytes[i + 3] & 1) << 4)
                    | ((ch_bytes[i + 4] & 1) << 3) | ((ch_bytes[i + 5] & 1) << 2)
                    | ((ch_bytes[i + 6] & 1) << 1) | (ch_bytes[i + 7] & 1)
                )
        else:
            for j in range(len(out)):
                i = j * 8
                out[j] = (
                    (ch_bytes[i] & 1) | ((ch_bytes[i + 1] & 1) << 1)
                    | ((ch_bytes[i + 2] & 1) << 2) | ((ch_bytes[i + 3] & 1) << 3)
                    | ((ch_bytes[i + 4] & 1) << 4) | ((ch_bytes[i + 5] & 1) << 5)
                    | ((ch_bytes[i + 6] & 1) << 6) | ((ch_bytes[i + 7] & 1) << 7)
                )
        return bytes(out)

    need = min(len(ch_bytes), max_bytes * 4)
    if need < 24:
        return b""
    out = bytearray(need // 4)
    if msb_first:
        for j in range(len(out)):
            i = j * 4
            out[j] = (
                ((ch_bytes[i] & 3) << 6) | ((ch_bytes[i + 1] & 3) << 4)
                | ((ch_bytes[i + 2] & 3) << 2) | (ch_bytes[i + 3] & 3)
            )
    else:
        for j in range(len(out)):
            i = j * 4
            out[j] = (
                (ch_bytes[i] & 3) | ((ch_bytes[i + 1] & 3) << 2)
                | ((ch_bytes[i + 2] & 3) << 4) | ((ch_bytes[i + 3] & 3) << 6)
            )
    return bytes(out)


def _lsb_candidates(ch_bytes: bytes, bits_per_ch: int = 1, msb_first: bool = True) -> list[bytes]:
    packed = _pack_lsb_bytes(ch_bytes, bits_per_ch=bits_per_ch, msb_first=msb_first, max_bytes=2048)
    if len(packed) < 6:
        return []
    cands: list[bytes] = []

    if _is_magic(packed) or packed.startswith(b"PK\x03\x04"):
        full = _pack_lsb_bytes(ch_bytes, bits_per_ch=bits_per_ch, msb_first=msb_first, max_bytes=8192)
        cands.append(full)
        return cands

    pref = bytearray()
    for val in packed:
        if val == 0:
            break
        if (32 <= val <= 126) or val in (9, 10, 13) or val >= 0xC2:
            pref.append(val)
        elif 0x80 <= val <= 0xBF and pref and pref[-1] >= 0x80:
            pref.append(val)
        else:
            break
    while pref and pref[-1] >= 0xC0:
        pref.pop()
    if len(pref) >= 6:
        try:
            s = pref.decode("utf-8").strip()
            if len(s) >= 6:
                cands.append(s.encode("utf-8"))
        except UnicodeDecodeError:
            asc = bytearray()
            for byte in pref:
                if (32 <= byte <= 126) or byte in (9, 10, 13):
                    asc.append(byte)
                else:
                    break
            if len(asc) >= 6:
                cands.append(bytes(asc).strip())

    if not cands:
        for m in re.finditer(rb"[\x20-\x7e\t\n\r]{10,512}", packed[:512]):
            seg = m.group(0).strip()
            if len(seg) >= 10:
                cands.append(seg)
                if len(cands) >= 2:
                    break

    for m in FLAG_BYTES_RE.finditer(packed):
        cands.append(m.group(0))

    return cands


def _build_pixel_lsb_streams(prefix: str, pix: bytes, width: int, height: int, bpp: int) -> list[tuple[str, bytes]]:
    streams: list[tuple[str, bytes]] = []
    if bpp == 3:
        streams.append((f"{prefix} RGB LSB", pix))
        bgr = bytearray(len(pix))
        bgr[0::3] = pix[2::3]
        bgr[1::3] = pix[1::3]
        bgr[2::3] = pix[0::3]
        streams.append((f"{prefix} BGR LSB", bytes(bgr)))
        streams.append((f"{prefix} R-channel LSB", pix[0::3]))
        streams.append((f"{prefix} G-channel LSB", pix[1::3]))
        streams.append((f"{prefix} B-channel LSB", pix[2::3]))
        if width > 1 and height > 8:
            cols = min(width, max(1, (16384 // max(height * 3, 1)) + 2))
            yx = bytearray()
            stride = width * 3
            for x in range(cols):
                off = x * 3
                for y in range(height):
                    p = y * stride + off
                    yx.extend(pix[p:p + 3])
            streams.append((f"{prefix} RGB-YX LSB", bytes(yx)))
    elif bpp == 4:
        rgb = bytearray()
        bgr = bytearray()
        for i in range(0, len(pix), 4):
            r, g, b = pix[i], pix[i + 1], pix[i + 2]
            rgb.extend((r, g, b))
            bgr.extend((b, g, r))
        streams.append((f"{prefix} RGB LSB", bytes(rgb)))
        streams.append((f"{prefix} RGBA LSB", pix))
        streams.append((f"{prefix} BGR LSB", bytes(bgr)))
        streams.append((f"{prefix} R-channel LSB", pix[0::4]))
        streams.append((f"{prefix} G-channel LSB", pix[1::4]))
        streams.append((f"{prefix} B-channel LSB", pix[2::4]))
        streams.append((f"{prefix} A-channel LSB", pix[3::4]))
    else:
        streams.append((f"{prefix} Gray/Index LSB", pix))
    return streams


def _parse_tiff_exif(tiff: bytes) -> list[tuple[str, bytes]]:
    if len(tiff) < 8:
        return []
    endian = "<" if tiff[:2] == b"II" else (">" if tiff[:2] == b"MM" else "")
    if not endian:
        return []
    magic, ifd0_off = struct.unpack(endian + "HI", tiff[2:8])
    if magic != 42:
        return []

    tag_names = {
        0x010D: "DocumentName", 0x010E: "ImageDescription", 0x010F: "Make",
        0x0110: "Model", 0x0131: "Software", 0x013B: "Artist", 0x013C: "HostComputer",
        0x8298: "Copyright", 0x9286: "UserComment", 0x9C9B: "XPTitle",
        0x9C9C: "XPComment", 0x9C9D: "XPAuthor", 0x9C9E: "XPKeywords",
        0x9C9F: "XPSubject", 0xA420: "ImageUniqueID", 0xA431: "BodySerialNumber",
        0xA434: "LensModel",
    }
    type_sizes = {1: 1, 2: 1, 3: 2, 4: 4, 5: 8, 6: 1, 7: 1, 8: 2, 9: 4, 10: 8}
    results: list[tuple[str, bytes]] = []
    visited: set[int] = set()
    queue = [ifd0_off]
    while queue and len(visited) < 16:
        off = queue.pop(0)
        if off in visited or off < 8 or off + 2 > len(tiff):
            continue
        visited.add(off)
        count = struct.unpack(endian + "H", tiff[off:off + 2])[0]
        pos = off + 2
        for _ in range(min(count, 256)):
            if pos + 12 > len(tiff):
                break
            tag, ftype, fcount, val_off = struct.unpack(endian + "HHII", tiff[pos:pos + 12])
            pos += 12
            if tag in (0x8769, 0x8825) and fcount == 1:
                queue.append(val_off)
                continue
            if tag not in tag_names:
                continue
            total = type_sizes.get(ftype, 0) * fcount
            if not (0 < total <= 65536):
                continue
            if total <= 4:
                raw_val = tiff[pos - 4:pos - 4 + total]
            else:
                if val_off + total > len(tiff):
                    continue
                raw_val = tiff[val_off:val_off + total]
            if tag == 0x9286:
                if raw_val.startswith(b"ASCII\x00\x00\x00"):
                    val_b = raw_val[8:].rstrip(b"\x00").strip()
                elif raw_val.startswith(b"UNICODE\x00"):
                    enc = "utf-16-le" if endian == "<" else "utf-16-be"
                    val_b = raw_val[8:].decode(enc, errors="ignore").rstrip("\x00").strip().encode("utf-8")
                else:
                    val_b = raw_val.rstrip(b"\x00").strip()
            elif 0x9C9B <= tag <= 0x9C9F:
                val_b = raw_val.decode("utf-16-le", errors="ignore").rstrip("\x00").strip().encode("utf-8")
            else:
                val_b = raw_val.rstrip(b"\x00").strip()
            if val_b:
                results.append((f"EXIF {tag_names[tag]}", val_b))
        if pos + 4 <= len(tiff):
            nxt_ifd = struct.unpack(endian + "I", tiff[pos:pos + 4])[0]
            if nxt_ifd:
                queue.append(nxt_ifd)
    return results


def _extract_xmp(xmp_bytes: bytes) -> list[tuple[str, bytes]]:
    s = xmp_bytes.decode("utf-8", errors="ignore")
    out: list[tuple[str, bytes]] = []
    for m in re.finditer(r"<([A-Za-z0-9_:\-]+)(?:\s[^>]*)?>([^<]{3,4096})</\1>", s):
        tag, val = m.group(1), html.unescape(m.group(2)).strip()
        if val and not _BOILERPLATE_META.match(val):
            out.append((f"XMP {tag}", val.encode("utf-8")))
    for m in re.finditer(r'([A-Za-z0-9_]+:[A-Za-z0-9_]+)="([^"]{4,4096})"', s):
        attr, val = m.group(1), html.unescape(m.group(2)).strip()
        if not attr.startswith("xmlns:") and val and not _BOILERPLATE_META.match(val):
            out.append((f"XMP {attr}", val.encode("utf-8")))
    return out


def _extract_png_parts(data: bytes) -> tuple[list[tuple[str, bytes]], bytes]:
    meta: list[tuple[str, bytes]] = []
    pos, n, iend_end = 8, len(data), -1
    while pos + 8 <= n:
        length, ctype = struct.unpack(">I4s", data[pos:pos + 8])
        if pos + 12 + length > n:
            break
        cdata = data[pos + 8:pos + 8 + length]
        pos += 12 + length
        if ctype == b"tEXt" and b"\x00" in cdata:
            kw, val = cdata.split(b"\x00", 1)
            if val.strip():
                meta.append((f"PNG tEXt ({kw.decode('latin-1', 'replace')})", val.strip()))
        elif ctype == b"zTXt" and b"\x00" in cdata:
            kw, rest = cdata.split(b"\x00", 1)
            if len(rest) >= 2 and rest[0] == 0:
                try:
                    val = zlib.decompressobj().decompress(rest[1:], 1_000_000).strip()
                    if val:
                        meta.append((f"PNG zTXt ({kw.decode('latin-1', 'replace')})", val))
                except Exception:
                    pass
        elif ctype == b"iTXt" and b"\x00" in cdata:
            kw_b, rest = cdata.split(b"\x00", 1)
            if len(rest) >= 2:
                comp_flag, comp_method = rest[0], rest[1]
                sub = rest[2:].split(b"\x00", 2)
                if len(sub) == 3:
                    val = sub[2]
                    if comp_flag == 1 and comp_method == 0:
                        try:
                            val = zlib.decompressobj().decompress(val, 1_000_000)
                        except Exception:
                            val = b""
                    if val.strip():
                        meta.append((f"PNG iTXt ({kw_b.decode('latin-1', 'replace')})", val.strip()))
        elif ctype == b"eXIf":
            meta.extend(_parse_tiff_exif(cdata))
        elif ctype == b"PLTE" and len(cdata) >= 12:
            for m in re.finditer(rb"[\x20-\x7e]{10,}", cdata):
                meta.append(("PNG PLTE (palette)", m.group(0).strip()))
        elif ctype not in _STANDARD_PNG_CHUNKS and 0 < len(cdata) <= 65536:
            cname = ctype.decode("latin-1", "replace")
            meta.append((f"PNG custom chunk ({cname})", cdata.strip(b"\x00")))
        elif ctype == b"IEND":
            iend_end = pos
            break
    trailing = data[iend_end:] if (iend_end != -1 and iend_end < n) else b""
    return meta, trailing


def _extract_jpeg_parts(data: bytes) -> tuple[list[tuple[str, bytes]], bytes]:
    meta: list[tuple[str, bytes]] = []
    pos, n, eoi_end = 2, len(data), -1
    while pos + 2 <= n:
        if data[pos] != 0xFF:
            pos += 1
            continue
        while pos < n and data[pos] == 0xFF:
            pos += 1
        if pos >= n:
            break
        marker = data[pos]
        pos += 1
        if marker == 0xD9:
            eoi_end = pos
            break
        if marker in (0x00, 0x01) or (0xD0 <= marker <= 0xD8):
            continue
        if pos + 2 > n:
            break
        seg_len = struct.unpack(">H", data[pos:pos + 2])[0]
        if seg_len < 2 or pos + seg_len > n:
            break
        seg_data = data[pos + 2:pos + seg_len]
        pos += seg_len
        if marker == 0xFE:
            val = seg_data.rstrip(b"\x00").strip()
            if val:
                meta.append(("JPEG Comment", val))
        elif marker == 0xE1:
            if seg_data.startswith(b"Exif\x00\x00"):
                meta.extend(_parse_tiff_exif(seg_data[6:]))
            elif seg_data.startswith(b"http://ns.adobe.com/xap/1.0/\x00"):
                meta.extend(_extract_xmp(seg_data[29:]))
            else:
                val = seg_data.strip(b"\x00")
                if val:
                    meta.append(("JPEG APP1", val))
        elif 0xE2 <= marker <= 0xEF:
            app_n = marker - 0xE0
            if seg_data.startswith(b"ICC_PROFILE\x00"):
                continue
            if seg_data.startswith(b"Photoshop 3.0\x00"):
                for m in re.finditer(rb"[\x20-\x7e]{8,512}", seg_data[14:]):
                    val = m.group(0).strip()
                    if val and not _BOILERPLATE_META.match(val.decode("ascii", "ignore")):
                        meta.append(("JPEG IPTC/APP13", val))
            else:
                val = seg_data.strip(b"\x00")
                if val and not seg_data.startswith(b"Adobe\x00"):
                    meta.append((f"JPEG APP{app_n}", val))
        elif marker == 0xDA:
            idx = pos
            while idx < n - 1:
                ff = data.find(b"\xff", idx)
                if ff == -1 or ff + 1 >= n:
                    break
                nxt = data[ff + 1]
                if nxt == 0x00 or (0xD0 <= nxt <= 0xD7):
                    idx = ff + 2
                    continue
                if nxt == 0xD9:
                    eoi_end = ff + 2
                    break
                idx = ff + 1
            break
    trailing = data[eoi_end:] if (eoi_end != -1 and eoi_end < n) else b""
    return meta, trailing


def _extract_gif_parts(data: bytes) -> tuple[list[tuple[str, bytes]], bytes]:
    meta: list[tuple[str, bytes]] = []
    pos, n = 13, len(data)
    if n < 14:
        return meta, b""
    packed = data[10]
    if packed & 0x80:
        gct_len = 3 * (2 ** ((packed & 0x07) + 1))
        gct = data[pos:pos + gct_len]
        for m in re.finditer(rb"[\x20-\x7e]{10,}", gct):
            meta.append(("GIF Palette", m.group(0).strip()))
        pos += gct_len
    trailer_end = -1
    while pos < n:
        b = data[pos]
        pos += 1
        if b == 0x3B:
            trailer_end = pos
            break
        elif b == 0x21:
            if pos >= n:
                break
            label = data[pos]
            pos += 1
            buf = bytearray()
            while pos < n:
                sz = data[pos]
                pos += 1
                if sz == 0:
                    break
                buf.extend(data[pos:pos + sz])
                pos += sz
            val = bytes(buf).strip(b"\x00 ")
            if label == 0xFE and val:
                meta.append(("GIF Comment", val))
            elif label == 0x01 and len(val) > 12:
                meta.append(("GIF PlainText", val[12:].strip()))
            elif label == 0xFF and val and not val.startswith((b"NETSCAPE2.0", b"ANIMEXTS1.0", b"XMP DataXMP")):
                meta.append(("GIF AppExt", val))
            elif label == 0xFF and val.startswith(b"XMP DataXMP"):
                meta.extend(_extract_xmp(val[11:]))
        elif b == 0x2C:
            if pos + 9 > n:
                break
            ipacked = data[pos + 8]
            pos += 9
            if ipacked & 0x80:
                pos += 3 * (2 ** ((ipacked & 0x07) + 1))
            if pos >= n:
                break
            pos += 1
            while pos < n:
                sz = data[pos]
                pos += 1
                if sz == 0:
                    break
                pos += sz
        else:
            break
    trailing = data[trailer_end:] if (trailer_end != -1 and trailer_end < n) else b""
    return meta, trailing


def _extract_bmp_parts(data: bytes) -> tuple[list[tuple[str, bytes]], bytes]:
    if len(data) < 54:
        return [], b""
    file_size, _, _, pix_off = struct.unpack("<IHHI", data[2:14])
    dib_size = struct.unpack("<I", data[14:18])[0]
    trailing = data[file_size:] if (54 <= file_size < len(data)) else b""
    streams: list[tuple[str, bytes]] = []
    if dib_size >= 40 and pix_off < len(data):
        width, height, _, bpp, comp = struct.unpack("<iiHHI", data[18:34])
        if comp == 0 and bpp in (24, 32) and width > 0 and abs(height) > 0:
            ch = bpp // 8
            row_bytes = ((width * bpp + 31) // 32) * 4
            h = abs(height)
            pix_data = data[pix_off:file_size if file_size <= len(data) else len(data)]
            max_rows = min(h, max(1, (65536 // max(width * ch, 1)) + 2))
            raw_bgr = bytearray()
            top_rgb = bytearray()
            for y in range(max_rows):
                off = y * row_bytes
                if off + width * ch <= len(pix_data):
                    raw_bgr.extend(pix_data[off:off + width * ch])
                src_y = (h - 1 - y) if height > 0 else y
                off2 = src_y * row_bytes
                if off2 + width * ch <= len(pix_data):
                    row = pix_data[off2:off2 + width * ch]
                    for i in range(0, len(row), ch):
                        top_rgb.extend((row[i + 2], row[i + 1], row[i]))
            if raw_bgr:
                streams.append(("BMP raw BGR LSB", bytes(raw_bgr)))
            if top_rgb:
                streams.append(("BMP RGB LSB", bytes(top_rgb)))
                streams.append(("BMP R-channel LSB", bytes(top_rgb[0::3])))
                streams.append(("BMP G-channel LSB", bytes(top_rgb[1::3])))
                streams.append(("BMP B-channel LSB", bytes(top_rgb[2::3])))
    return streams, trailing


def _extract_webp_parts(data: bytes) -> tuple[list[tuple[str, bytes]], bytes]:
    meta: list[tuple[str, bytes]] = []
    riff_size = struct.unpack("<I", data[4:8])[0] + 8
    trailing = data[riff_size:] if riff_size < len(data) else b""
    pos, n = 12, min(len(data), riff_size)
    while pos + 8 <= n:
        fourcc = data[pos:pos + 4]
        sz = struct.unpack("<I", data[pos + 4:pos + 8])[0]
        cdata = data[pos + 8:pos + 8 + sz]
        pos += 8 + sz + (sz & 1)
        if fourcc == b"EXIF":
            meta.extend(_parse_tiff_exif(cdata[6:] if cdata.startswith(b"Exif\x00\x00") else cdata))
        elif fourcc == b"XMP ":
            meta.extend(_extract_xmp(cdata))
    return meta, trailing


def _extract_svg_parts(data: bytes) -> list[tuple[str, bytes]]:
    s = data.decode("utf-8", errors="ignore")
    meta: list[tuple[str, bytes]] = []
    for m in re.finditer(r"<!--(.*?)-->", s, re.DOTALL):
        val = html.unescape(m.group(1)).strip()
        if val and not _BOILERPLATE_META.match(val):
            meta.append(("SVG Comment", val.encode("utf-8")))
    for m in re.finditer(r"<(?:title|desc|metadata|text|tspan)\b[^>]*>([^<]{3,4096})</", s, re.IGNORECASE):
        val = html.unescape(m.group(1)).strip()
        if val and not _BOILERPLATE_META.match(val):
            meta.append(("SVG Element", val.encode("utf-8")))
    for m in re.finditer(r'(?:data-[a-z0-9_\-]+|id|aria-label)="([^"]{6,1024})"', s, re.IGNORECASE):
        val = html.unescape(m.group(1)).strip()
        if val and not _BOILERPLATE_META.match(val):
            meta.append(("SVG Attribute", val.encode("utf-8")))
    return meta


_COMMON_STEGO_PASSWORDS = (
    "password", "secret", "stego", "steg", "admin", "flag",
    "123456", "pass", "hidden", "ctf", "tryhackme",
)

_IGNORE_TRAILING_STR = re.compile(
    r"(?i)^(?:IHDR|PLTE|IDAT|IEND|tRNS|cHRM|gAMA|iCCP|sBIT|sRGB|bKGD|hIST|pHYs|sPLT|tIME|eXIf|JFIF|Exif|Rar!|Adobe|ICC_PROFILE)$"
)


def _read_vint(buf: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    n = len(buf)
    for _ in range(10):
        if pos >= n:
            return val, pos
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            break
        shift += 7
    return val, pos


def _parse_rar4(blob: bytes) -> tuple[list[tuple[str, bytes]], list[str], bool, int]:
    """Pure-Python RAR4 parser: extracts filenames and Store-mode (uncompressed) entries."""
    extracted: list[tuple[str, bytes]] = []
    notices: list[str] = []
    needs_ext = False
    end_pos = 0
    if not blob.startswith(b"Rar!\x1a\x07\x00"):
        return extracted, notices, needs_ext, end_pos

    pos, n = 7, len(blob)
    entries_seen = 0
    while pos + 7 <= n and entries_seen < 64:
        _, htype, hflags, hsize = struct.unpack_from("<HBHH", blob, pos)
        if hsize < 7 or pos + hsize > n:
            break
        add_size = 0
        if (hflags & 0x8000) and pos + 11 <= n:
            add_size = struct.unpack_from("<I", blob, pos + 7)[0]

        if htype == 0x74 and hsize >= 32:
            entries_seen += 1
            pack_size, unp_size, _, _, _, _, method, name_size, _ = struct.unpack_from(
                "<IIBIIBBHI", blob, pos + 7
            )
            name_off = pos + 32
            if (hflags & 0x0100) and pos + 40 <= n:
                high_pack, high_unp = struct.unpack_from("<II", blob, pos + 32)
                pack_size |= high_pack << 32
                unp_size |= high_unp << 32
                name_off = pos + 40
            add_size = pack_size

            raw_name = blob[name_off:min(pos + hsize, name_off + name_size)]
            if (hflags & 0x0200) and b"\x00" in raw_name:
                raw_name = raw_name.split(b"\x00", 1)[0]
            fname = raw_name.decode("utf-8", errors="replace").strip()
            is_dir = (hflags & 0x00E0) == 0x00E0
            is_enc = bool(hflags & 0x0004)
            data_start = pos + hsize
            data_end = min(n, data_start + pack_size)

            if fname and not is_dir:
                if is_enc:
                    needs_ext = True
                    notices.append(
                        f"Embedded RAR4 entry '{fname}' is password-protected "
                        f"(try: peel -k <password> or peel -w <wordlist> <image>)"
                    )
                elif method == 0x30:
                    if pack_size <= MAX_FILE_SIZE:
                        extracted.append((fname, blob[data_start:data_end]))
                    else:
                        notices.append(f"Embedded RAR4 entry '{fname}' exceeds size limit — skipped.")
                else:
                    needs_ext = True
                    notices.append(
                        f"Embedded RAR4 entry '{fname}' ({unp_size} bytes, compressed) detected."
                    )

        next_pos = pos + hsize + add_size
        end_pos = min(n, next_pos)
        if htype == 0x7B or next_pos <= pos:
            break
        pos = next_pos

    return extracted, notices, needs_ext, end_pos


def _parse_rar5(blob: bytes) -> tuple[list[tuple[str, bytes]], list[str], bool, int]:
    """Pure-Python RAR5 parser: extracts filenames and Store-mode entries."""
    extracted: list[tuple[str, bytes]] = []
    notices: list[str] = []
    needs_ext = False
    end_pos = 0
    if not blob.startswith(b"Rar!\x1a\x07\x01\x00"):
        return extracted, notices, needs_ext, end_pos

    pos, n = 8, len(blob)
    entries_seen = 0
    while pos + 6 <= n and entries_seen < 64:
        pos += 4  # CRC32
        hsize, body_start = _read_vint(blob, pos)
        if hsize <= 0 or body_start + hsize > n:
            break
        p = body_start
        htype, p = _read_vint(blob, p)
        hflags, p = _read_vint(blob, p)
        if hflags & 0x0001:
            _, p = _read_vint(blob, p)  # extra_size
        data_size = 0
        if hflags & 0x0002:
            data_size, p = _read_vint(blob, p)

        if htype == 2:  # File header
            entries_seen += 1
            file_flags, p = _read_vint(blob, p)
            unp_size, p = _read_vint(blob, p)
            _, p = _read_vint(blob, p)  # attrs
            if file_flags & 0x0002:
                p += 4  # mtime
            if file_flags & 0x0004:
                p += 4  # crc32
            comp_info, p = _read_vint(blob, p)
            _, p = _read_vint(blob, p)  # host_os
            name_len, p = _read_vint(blob, p)
            fname = blob[p:min(body_start + hsize, p + name_len)].decode("utf-8", errors="replace").strip()
            comp_method = (comp_info >> 7) & 0x07
            is_dir = bool(file_flags & 0x0001)
            data_start = body_start + hsize
            data_end = min(n, data_start + data_size)
            if fname and not is_dir:
                if comp_method == 0 and data_size <= MAX_FILE_SIZE:
                    extracted.append((fname, blob[data_start:data_end]))
                else:
                    needs_ext = True
                    notices.append(f"Embedded RAR5 entry '{fname}' ({unp_size} bytes, compressed) detected.")

        next_pos = body_start + hsize + data_size
        end_pos = min(n, next_pos)
        if htype == 5 or next_pos <= pos:
            break
        pos = next_pos

    return extracted, notices, needs_ext, end_pos


def _extract_archive_external(
    archive_bytes: bytes,
    ext: str,
    key: str | None = None,
    wordlist: str | None = None,
) -> list[tuple[str, bytes]]:
    """Fallback archive extractor via unrar/unar/7z/7zz/bsdtar for compressed or encrypted RAR/7z."""
    tools: list[tuple[str, str]] = []
    if ext == ".rar":
        for name in ("unrar", "unar", "7z", "7zz", "bsdtar"):
            if shutil.which(name):
                tools.append((name, shutil.which(name) or name))
    else:
        for name in ("7z", "7zz", "unar", "bsdtar"):
            if shutil.which(name):
                tools.append((name, shutil.which(name) or name))
    if not tools:
        return []

    passwords: list[str] = [key] if key is not None else [""]
    if key is None and wordlist and os.path.isfile(wordlist):
        try:
            with open(wordlist, "r", encoding="utf-8", errors="ignore") as wf:
                for line in wf:
                    w = line.strip()
                    if w:
                        passwords.append(w)
                    if len(passwords) >= 200:
                        break
        except OSError:
            pass

    results: list[tuple[str, bytes]] = []
    try:
        with tempfile.TemporaryDirectory() as td:
            arch_path = os.path.join(td, f"carved{ext}")
            out_dir = os.path.join(td, "out")
            with open(arch_path, "wb") as fp:
                fp.write(archive_bytes)

            tname, tpath = tools[0]
            for pw in passwords:
                os.makedirs(out_dir, exist_ok=True)
                if tname == "unrar":
                    cmd = [tpath, "x", "-o+", f"-p{pw}" if pw else "-p-", arch_path, out_dir + os.sep]
                elif tname in ("7z", "7zz"):
                    cmd = [tpath, "x", "-y", f"-p{pw}", f"-o{out_dir}", arch_path]
                elif tname == "unar":
                    cmd = [tpath, "-f", "-o", out_dir] + (["-p", pw] if pw else []) + [arch_path]
                else:
                    cmd = [tpath, "-xf", arch_path, "-C", out_dir]
                try:
                    subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=5)
                except Exception:
                    continue

                for root, _, files in os.walk(out_dir):
                    for fn in sorted(files):
                        fp_full = os.path.join(root, fn)
                        try:
                            if os.path.getsize(fp_full) <= MAX_FILE_SIZE:
                                with open(fp_full, "rb") as rf:
                                    data = rf.read()
                                if data:
                                    rel = os.path.relpath(fp_full, out_dir)
                                    results.append((rel, data))
                        except OSError:
                            pass
                if results:
                    break
    except Exception:
        pass
    return results


def _carve_png_at(buf: bytes, start: int) -> bytes | None:
    if not buf[start:].startswith(b"\x89PNG\r\n\x1a\n"):
        return None
    pos = start + 8
    n = len(buf)
    while pos + 12 <= n:
        length, ctype = struct.unpack_from(">I4s", buf, pos)
        end = pos + 12 + length
        if end > n:
            return None
        pos = end
        if ctype == b"IEND":
            return buf[start:end]
    return None


def _carve_jpeg_at(buf: bytes, start: int) -> bytes | None:
    if not buf[start:].startswith(b"\xff\xd8\xff"):
        return None
    eoi = buf.find(b"\xff\xd9", start + 3)
    if eoi == -1:
        return None
    return buf[start:eoi + 2]


def _extract_trailing_strings(blob: bytes) -> list[bytes]:
    """Find meaningful printable ASCII clues embedded inside binary trailing regions."""
    out: list[bytes] = []
    seen: set[bytes] = set()
    for m in re.finditer(rb"[\x20-\x7e]{6,512}", blob):
        seg = m.group(0).strip()
        if len(seg) < 6 or seg in seen:
            continue
        s = seg.decode("ascii", errors="ignore")
        if _IGNORE_TRAILING_STR.match(s) or _BOILERPLATE_META.match(s):
            continue
        if (
            FLAG_RE.search(s)
            or text_score(seg) >= MEANINGFUL
            or (len(seg) >= 8 and "_" in s and re.fullmatch(r"[A-Za-z0-9_!?.\-{}\[\]@:]+", s))
        ):
            seen.add(seg)
            out.append(seg)
            if len(out) >= 12:
                break
    return out


def _carve_embedded_files(
    data: bytes,
    trailing: bytes,
    img_type: str,
    key: str | None,
    wordlist: str | None = None,
) -> tuple[list[tuple[str, str | None, bytes]], list[str]]:
    """Return list of (source_label, filename_or_None, content_bytes) plus notices."""
    payloads: list[tuple[str, str | None, bytes]] = []
    notices: list[str] = []
    carved_blobs: set[bytes] = set()

    # 1) Embedded ZIP (prioritize trailing EOF region first)
    zip_candidates: list[bytes] = []
    seen_offsets: set[int] = set()
    trailing_base = len(data) - len(trailing) if trailing else -1

    if trailing:
        pos = 0
        while len(zip_candidates) < 8:
            off = trailing.find(b"PK\x03\x04", pos)
            if off == -1:
                break
            abs_off = trailing_base + off
            if abs_off not in seen_offsets:
                seen_offsets.add(abs_off)
                zip_candidates.append(trailing[off:])
            pos = off + 4

    pos = 0
    while len(zip_candidates) < 16:
        off = data.find(b"PK\x03\x04", pos)
        if off == -1:
            break
        if off not in seen_offsets:
            seen_offsets.add(off)
            zip_candidates.append(data[off:])
        pos = off + 4

    pw_list: list[bytes | None] = [key.encode("utf-8")] if key is not None else [None]
    if key is None and wordlist and os.path.isfile(wordlist):
        try:
            with open(wordlist, "r", encoding="utf-8", errors="ignore") as wf:
                for line in wf:
                    w = line.strip()
                    if w:
                        pw_list.append(w.encode("utf-8"))
                    if len(pw_list) >= 500:
                        break
        except OSError:
            pass

    for blob in zip_candidates:
        try:
            with zipfile.ZipFile(io.BytesIO(blob)) as zf:
                entries = zf.infolist()[:16]
                if not entries:
                    continue
                for info in entries:
                    if info.is_dir():
                        continue
                    if info.file_size > MAX_ZIP_ENTRY_SIZE:
                        notices.append(
                            f"Embedded ZIP entry '{info.filename}' exceeds "
                            f"{MAX_ZIP_ENTRY_SIZE // (1024 * 1024)} MB safety limit — skipped."
                        )
                        continue
                    content = None
                    used_pw = None
                    pw_failed = False
                    for pwd in pw_list:
                        try:
                            with zf.open(info, pwd=pwd) as zfp:
                                content = zfp.read(MAX_ZIP_ENTRY_SIZE + 1)
                            used_pw = pwd.decode("utf-8", "replace") if pwd else None
                            break
                        except RuntimeError:
                            pw_failed = True
                            continue
                        except Exception:
                            break
                    if content is not None:
                        if len(content) > MAX_ZIP_ENTRY_SIZE:
                            notices.append(
                                f"Embedded ZIP entry '{info.filename}' exceeded "
                                f"{MAX_ZIP_ENTRY_SIZE // (1024 * 1024)} MB while decompressing — skipped."
                            )
                            continue
                        if content:
                            tag = f"Embedded ZIP ({info.filename})" + (f" [pass='{used_pw}']" if used_pw and key is None else "")
                            payloads.append((tag, info.filename, content))
                            carved_blobs.add(content[:128])
                    elif pw_failed:
                        notices.append(
                            f"Embedded ZIP entry '{info.filename}' is password-protected "
                            f"(try: peel -k <password> or peel -w <wordlist> <image>)"
                        )
                break
        except Exception:
            continue

    # 2) Embedded RAR4 / RAR5 (pure-Python + external tool fallback)
    rar_off = trailing.find(b"Rar!\x1a\x07") if trailing else -1
    if rar_off != -1:
        rar_blob = trailing[rar_off:]
        if rar_blob.startswith(b"Rar!\x1a\x07\x01\x00"):
            rar_files, rar_notices, needs_ext, rar_end = _parse_rar5(rar_blob)
        else:
            rar_files, rar_notices, needs_ext, rar_end = _parse_rar4(rar_blob)

        if needs_ext:
            ext_files = _extract_archive_external(rar_blob, ".rar", key=key, wordlist=wordlist)
            if ext_files:
                seen_names = {fn for fn, _ in rar_files}
                for fn, content in ext_files:
                    if fn not in seen_names:
                        rar_files.append((fn, content))
                rar_notices = [n for n in rar_notices if "compressed" not in n]
            elif not rar_files:
                rar_notices.append(
                    "Install unrar/7z/bsdtar to decompress embedded RAR archive entries."
                )

        notices.extend(rar_notices)
        for fn, content in rar_files:
            payloads.append((f"Embedded RAR ({fn})", fn, content))
            carved_blobs.add(content[:128])

        # Inspect any extra trailing bytes left after the RAR archive ends
        if rar_end and rar_end < len(rar_blob):
            after_rar = rar_blob[rar_end:].strip(b"\x00\r\n\t ")
            if after_rar:
                payloads.append(("Post-RAR trailing data", None, after_rar))

    # 3) Embedded 7z archive
    sz_off = trailing.find(b"7z\xbc\xaf\x27\x1c") if trailing else -1
    if sz_off != -1:
        ext_7z = _extract_archive_external(trailing[sz_off:], ".7z", key=key, wordlist=wordlist)
        if ext_7z:
            for fn, content in ext_7z:
                payloads.append((f"Embedded 7z ({fn})", fn, content))
                carved_blobs.add(content[:128])
        else:
            notices.append(
                f"Detected embedded 7z archive inside {img_type} trailing data (+{sz_off} bytes after EOF) — "
                f"install 7z/p7zip to auto-extract."
            )

    # 4) Standalone nested PNG/JPEG/PDF/compressed streams inside trailing data
    if trailing and len(trailing) >= 8:
        png_off = trailing.find(b"\x89PNG\r\n\x1a\n")
        if png_off != -1:
            carved_png = _carve_png_at(trailing, png_off)
            if carved_png and carved_png[:128] not in carved_blobs:
                payloads.append((f"Carved PNG (+{png_off}B after EOF)", f"carved_{png_off}.png", carved_png))
                carved_blobs.add(carved_png[:128])
            elif not carved_png:
                notices.append(
                    f"Detected partial nested PNG inside {img_type} trailing data (+{png_off} bytes after EOF)."
                )

        jpg_off = trailing.find(b"\xff\xd8\xff")
        if jpg_off != -1:
            carved_jpg = _carve_jpeg_at(trailing, jpg_off)
            if carved_jpg and carved_jpg[:128] not in carved_blobs:
                payloads.append((f"Carved JPEG (+{jpg_off}B after EOF)", f"carved_{jpg_off}.jpg", carved_jpg))
                carved_blobs.add(carved_jpg[:128])

        pdf_off = trailing.find(b"%PDF-")
        if pdf_off != -1:
            notices.append(
                f"Detected nested PDF inside {img_type} trailing data (+{pdf_off} bytes after EOF) — "
                f"carve with binwalk/dd to inspect separately."
            )

        for magic, lbl, fn in (
            (b"\x1f\x8b\x08", "Carved Gzip", lambda b: zlib.decompressobj(31).decompress(b, 8_000_000)),
            (b"BZh", "Carved Bzip2", lambda b: bz2.BZ2Decompressor().decompress(b, 8_000_000)),
            (b"\xfd7zXZ\x00", "Carved XZ", lambda b: lzma.LZMADecompressor().decompress(b, max_length=8_000_000)),
        ):
            off = trailing.find(magic)
            if off > 0:
                try:
                    out = fn(trailing[off:])
                    if out and out[:128] not in carved_blobs:
                        payloads.append((lbl, None, out))
                        carved_blobs.add(out[:128])
                except Exception:
                    pass

    return payloads, notices


def _run_optional_external_tools(
    filepath: str,
    img_type: str,
    key: str | None,
    wordlist: str | None = None,
    deadline: float | None = None,
) -> tuple[list[tuple[str, str | None, bytes]], list[str]]:
    payloads: list[tuple[str, str | None, bytes]] = []
    notices: list[str] = []
    abs_path = os.path.abspath(filepath)

    if img_type in ("JPEG", "BMP"):
        steghide_bin = shutil.which("steghide")
        if steghide_bin:
            if key is not None:
                passphrases = [key]
            else:
                stem = os.path.splitext(os.path.basename(filepath))[0]
                passphrases = [""]
                if wordlist and os.path.isfile(wordlist):
                    try:
                        with open(wordlist, "r", encoding="utf-8", errors="ignore") as wf:
                            for line in wf:
                                w = line.strip()
                                if w:
                                    passphrases.append(w)
                    except OSError:
                        pass
                else:
                    if stem:
                        passphrases.append(stem)
                    passphrases.extend(_COMMON_STEGO_PASSWORDS)

            try:
                with tempfile.TemporaryDirectory() as td:
                    for pw in passphrases:
                        if deadline is not None and time.monotonic() > deadline:
                            break
                        proc = subprocess.run(
                            [steghide_bin, "extract", "-sf", abs_path, "-p", pw, "-f"],
                            cwd=td,
                            stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL,
                            timeout=4,
                        )
                        if proc.returncode == 0:
                            found_any = False
                            for fn in sorted(os.listdir(td)):
                                out_path = os.path.join(td, fn)
                                if os.path.isfile(out_path):
                                    with open(out_path, "rb") as f:
                                        content = f.read(MAX_FILE_SIZE)
                                    if content:
                                        pw_desc = f"pass='{pw}'" if pw else "empty passphrase"
                                        payloads.append((f"steghide ({fn}, {pw_desc})", fn, content))
                                        found_any = True
                            if found_any:
                                break
            except Exception:
                pass
        else:
            notices.append("__MISSING_STEGHIDE__")

        outguess_bin = shutil.which("outguess")
        if img_type == "JPEG" and outguess_bin:
            try:
                with tempfile.TemporaryDirectory() as td:
                    out_path = os.path.join(td, "outguess.bin")
                    cmd = [outguess_bin, "-r"]
                    if key:
                        cmd += ["-k", key]
                    cmd += [abs_path, out_path]
                    proc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=4)
                    if proc.returncode == 0 and os.path.isfile(out_path):
                        with open(out_path, "rb") as f:
                            content = f.read(2_000_000)
                        if content and (
                            _is_magic(content)
                            or detect_image_type(content) is not None
                            or (_is_text(content) and text_score(content) >= MEANINGFUL)
                        ):
                            payloads.append(("outguess", "outguess.txt", content))
            except Exception:
                pass

    if img_type in ("PNG", "JPEG", "GIF", "BMP", "WEBP", "TIFF") and shutil.which("zbarimg"):
        try:
            proc = subprocess.run(
                ["zbarimg", "--quiet", "--raw", abs_path],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                timeout=4,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                for line in proc.stdout.splitlines():
                    line = line.strip()
                    if line:
                        payloads.append(("QR/Barcode (zbarimg)", None, line))
        except Exception:
            pass

    return payloads, notices


@dataclass
class ImageFinding:
    source: str
    result: Result


def _repair_broken_png(data: bytes) -> bytes | None:
    if len(data) < 33 or data.startswith(b"\x89PNG\r\n\x1a\n"):
        return None
    ihdr_pos = data.find(b"IHDR")
    if ihdr_pos >= 4 and ihdr_pos + 21 <= len(data):
        repaired = b"\x89PNG\r\n\x1a\n" + data[ihdr_pos - 4:]
        if b"IEND" in repaired:
            return repaired
    if len(data) >= 25 and data[4:8] == b"\r\n\x1a\n" and b"IEND" in data:
        return b"\x89PNG" + data[4:]
    return None


def _extract_elf_strings(data: bytes) -> list[bytes]:
    if not data.startswith(b"\x7fELF") or len(data) > MAX_FILE_SIZE:
        return []
    hits: list[bytes] = []
    seen: set[bytes] = set()
    for m in re.finditer(rb"[\x20-\x7e]{4,256}", data):
        seg = m.group(0).strip()
        if len(seg) < 4 or seg in seen:
            continue
        s = seg.decode("ascii", errors="ignore")
        if FLAG_RE.search(s) or text_score(seg) >= MEANINGFUL or "{" in s and "}" in s:
            seen.add(seg)
            hits.append(seg)
            if len(hits) >= 20:
                break
    return hits


def _encode_png(w: int, h: int, pixels: bytes, color_type: int = 2) -> bytes:
    """Fast pure-Python 8-bit PNG encoder (color_type: 0=Gray, 2=RGB)."""
    def _chunk(ctype: bytes, data: bytes) -> bytes:
        c = ctype + data
        return struct.pack(">I", len(data)) + c + struct.pack(">I", zlib.crc32(c) & 0xFFFFFFFF)

    bpp = 1 if color_type == 0 else 3
    stride_in = w * bpp
    stride_out = stride_in + 1
    raw = bytearray(stride_out * h)
    mv_in = memoryview(pixels)
    mv_out = memoryview(raw)
    for y in range(h):
        mv_out[y * stride_out + 1 : (y + 1) * stride_out] = mv_in[y * stride_in : (y + 1) * stride_in]
    ihdr = struct.pack(">IIBBBBB", w, h, 8, color_type, 0, 0, 0)
    idat = zlib.compress(raw, level=1)
    return b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b"")


def _png_decode_full_rgb(data: bytes) -> tuple[bytes, int, int, int] | None:
    """Pure-Python full-height PNG decoder returning 8-bit RGB (bpp=3) or RGBA (bpp=4)."""
    if not data.startswith(b"\x89PNG\r\n\x1a\n"):
        return None
    pos, n = 8, len(data)
    width = height = bit_depth = color_type = interlace = 0
    idat = bytearray()
    palette = b""
    while pos + 8 <= n:
        length, ctype = struct.unpack_from(">I4s", data, pos)
        if pos + 12 + length > n:
            break
        cdata = data[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR" and len(cdata) >= 13:
            width, height, bit_depth, color_type, comp, filt, interlace = struct.unpack(">IIBBBBB", cdata[:13])
            if bit_depth != 8 or comp != 0 or filt != 0 or interlace != 0:
                return None
            if width <= 0 or height <= 0 or width * height > 4_000_000:
                return None
        elif ctype == b"PLTE":
            palette = cdata
        elif ctype == b"IDAT":
            idat.extend(cdata)
        elif ctype == b"IEND":
            break
    bpp = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(color_type)
    if not bpp or not width or not height or not idat:
        return None
    try:
        raw = zlib.decompressobj().decompress(bytes(idat), 32 * 1024 * 1024)
    except Exception:
        return None
    stride = width * bpp
    if len(raw) < height * (stride + 1):
        return None

    out = bytearray(height * stride)
    prev = bytearray(stride)
    idx = 0
    out_off = 0
    for _ in range(height):
        ftype = raw[idx]
        idx += 1
        row = bytearray(raw[idx : idx + stride])
        idx += stride
        if ftype == 1:
            for i in range(bpp, stride):
                row[i] = (row[i] + row[i - bpp]) & 255
        elif ftype == 2:
            for i in range(stride):
                row[i] = (row[i] + prev[i]) & 255
        elif ftype == 3:
            for i in range(bpp):
                row[i] = (row[i] + (prev[i] >> 1)) & 255
            for i in range(bpp, stride):
                row[i] = (row[i] + ((row[i - bpp] + prev[i]) >> 1)) & 255
        elif ftype == 4:
            for i in range(bpp):
                row[i] = (row[i] + prev[i]) & 255
            for i in range(bpp, stride):
                a = row[i - bpp]
                b = prev[i]
                c = prev[i - bpp]
                p = a + b - c
                pa = p - a if p >= a else a - p
                pb = p - b if p >= b else b - p
                pc = p - c if p >= c else c - p
                row[i] = (row[i] + (a if pa <= pb and pa <= pc else (b if pb <= pc else c))) & 255
        elif ftype != 0:
            return None
        out[out_off : out_off + stride] = row
        out_off += stride
        prev = row

    if color_type == 2:
        return bytes(out), width, height, 3
    if color_type == 6:
        return bytes(out), width, height, 4
    if color_type == 0:
        rgb = bytearray(width * height * 3)
        rgb[0::3] = out
        rgb[1::3] = out
        rgb[2::3] = out
        return bytes(rgb), width, height, 3
    if color_type == 4:
        rgba = bytearray(width * height * 4)
        g = out[0::2]
        rgba[0::4] = g
        rgba[1::4] = g
        rgba[2::4] = g
        rgba[3::4] = out[1::2]
        return bytes(rgba), width, height, 4
    if color_type == 3 and len(palette) >= 3:
        plen = len(palette) // 3
        rgb = bytearray(width * height * 3)
        j = 0
        for idx_val in out:
            p_off = (idx_val if idx_val < plen else 0) * 3
            rgb[j] = palette[p_off]
            rgb[j + 1] = palette[p_off + 1]
            rgb[j + 2] = palette[p_off + 2]
            j += 3
        return bytes(rgb), width, height, 3
    return None


def _bmp_decode_full_rgb(data: bytes) -> tuple[bytes, int, int, int] | None:
    if len(data) < 54 or not data.startswith(b"BM"):
        return None
    pix_off = struct.unpack_from("<I", data, 10)[0]
    w, h_raw = struct.unpack_from("<ii", data, 18)
    bits_pp = struct.unpack_from("<H", data, 28)[0]
    comp = struct.unpack_from("<I", data, 30)[0]
    h = abs(h_raw)
    if comp != 0 or bits_pp not in (24, 32) or w <= 0 or h <= 0 or w * h > 4_000_000:
        return None
    src_bpp = bits_pp // 8
    row_stride = ((w * src_bpp + 3) // 4) * 4
    if pix_off + row_stride * h > len(data):
        return None
    rgb = bytearray(w * h * 3)
    for y in range(h):
        sy = (h - 1 - y) if h_raw > 0 else y
        src_row = data[pix_off + sy * row_stride : pix_off + sy * row_stride + w * src_bpp]
        dst_off = y * w * 3
        rgb[dst_off : dst_off + w * 3 : 3] = src_row[2::src_bpp]
        rgb[dst_off + 1 : dst_off + w * 3 : 3] = src_row[1::src_bpp]
        rgb[dst_off + 2 : dst_off + w * 3 : 3] = src_row[0::src_bpp]
    return bytes(rgb), w, h, 3


def _decode_full_image_pixels(data: bytes, img_type: str) -> tuple[bytes, int, int, int] | None:
    try:
        from PIL import Image  # type: ignore
        with Image.open(io.BytesIO(data)) as im:
            if im.width * im.height > 4_000_000:
                return None
            if im.mode in ("RGBA", "LA") or (im.mode == "P" and "transparency" in im.info):
                conv = im.convert("RGBA")
                return conv.tobytes(), conv.width, conv.height, 4
            conv = im.convert("RGB")
            return conv.tobytes(), conv.width, conv.height, 3
    except Exception:
        pass
    if img_type == "PNG":
        return _png_decode_full_rgb(data)
    if img_type == "BMP":
        return _bmp_decode_full_rgb(data)
    return None


def _make_contact_sheet(tiles: list[tuple[str, bytes, int]], w: int, h: int) -> bytes | None:
    if not tiles:
        return None
    tiles = tiles[:9]
    cols = min(3, len(tiles))
    rows = (len(tiles) + cols - 1) // cols
    tw = min(w, 360)
    th = max(1, int(h * (tw / w)))
    if th > 360:
        th = 360
        tw = max(1, int(w * (th / h)))
    pad = 4
    cw = cols * tw + (cols + 1) * pad
    ch = rows * th + (rows + 1) * pad
    canvas = bytearray(cw * ch * 3)
    canvas[:] = b"\x28" * len(canvas)

    xs = [int(x * w / tw) for x in range(tw)]
    ys = [int(y * h / th) for y in range(th)]

    for t_idx, (_, pix, bpp) in enumerate(tiles):
        r_idx, c_idx = divmod(t_idx, cols)
        ox = pad + c_idx * (tw + pad)
        oy = pad + r_idx * (th + pad)
        for dy, sy in enumerate(ys):
            dst_row_off = ((oy + dy) * cw + ox) * 3
            if bpp == 1:
                src_row_off = sy * w
                for dx, sx in enumerate(xs):
                    v = pix[src_row_off + sx]
                    p = dst_row_off + dx * 3
                    canvas[p] = v
                    canvas[p + 1] = v
                    canvas[p + 2] = v
            else:
                src_row_off = sy * w * 3
                for dx, sx in enumerate(xs):
                    sp = src_row_off + sx * 3
                    dp = dst_row_off + dx * 3
                    canvas[dp] = pix[sp]
                    canvas[dp + 1] = pix[sp + 1]
                    canvas[dp + 2] = pix[sp + 2]
    return _encode_png(cw, ch, bytes(canvas), color_type=2)


def _analyze_visual_planes(
    data: bytes,
    img_type: str,
    force: bool = False,
    deadline: float | None = None,
) -> tuple[list[ImageFinding], list[tuple[str, bytes]], list[str]]:
    findings: list[ImageFinding] = []
    files: list[tuple[str, bytes]] = []
    notices: list[str] = []

    decoded = _decode_full_image_pixels(data, img_type)
    if not decoded:
        if force:
            notices.append(f"Visual bit-plane decoding is not supported for this {img_type} variant (install python3-pillow for full format support).")
        return findings, files, notices

    pix, w, h, bpp = decoded
    r_ch = pix[0::bpp]
    g_ch = pix[1::bpp]
    b_ch = pix[2::bpp]
    a_ch = pix[3::bpp] if bpp == 4 else None

    r_lo, r_hi = min(r_ch), max(r_ch)
    g_lo, g_hi = min(g_ch), max(g_ch)
    b_lo, b_hi = min(b_ch), max(b_ch)
    a_lo, a_hi = (min(a_ch), max(a_ch)) if a_ch is not None else (255, 255)

    has_variation = (r_hi > r_lo) or (g_hi > g_lo) or (b_hi > b_lo)
    is_dark = has_variation and max(r_hi, g_hi, b_hi) <= 40
    is_low_contrast = has_variation and max(r_hi - r_lo, g_hi - g_lo, b_hi - b_lo) <= 24
    has_hidden_alpha = a_ch is not None and a_lo < 255 and a_hi > a_lo

    if not force and not (is_dark or is_low_contrast or has_hidden_alpha):
        return findings, files, notices

    def _stretch(ch: bytes, lo: int, hi: int) -> bytes:
        if hi <= lo:
            return bytes(len(ch))
        span = hi - lo
        tbl = bytes(min(255, int((i - lo) * 255 / span)) if i >= lo else 0 for i in range(256))
        return ch.translate(tbl)

    def _hash_tbl(seed: int) -> bytes:
        return bytes(((i * 97 + seed * 53 + (i ^ seed) * 31) * 17) & 255 for i in range(256))

    sheet_tiles: list[tuple[str, bytes, int]] = []
    ocr_candidates: list[tuple[str, bytes]] = []

    # 1) Auto-contrast (per-channel stretch)
    ac_rgb = bytearray(w * h * 3)
    ac_rgb[0::3] = _stretch(r_ch, r_lo, r_hi)
    ac_rgb[1::3] = _stretch(g_ch, g_lo, g_hi)
    ac_rgb[2::3] = _stretch(b_ch, b_lo, b_hi)
    ac_bytes = bytes(ac_rgb)
    ac_png = _encode_png(w, h, ac_bytes, color_type=2)
    files.append(("plane_autocontrast.png", ac_png))
    sheet_tiles.append(("autocontrast", ac_bytes, 3))
    ocr_candidates.append(("Auto-Contrast", ac_png))

    # 2) Stegsolve Random Colour Map
    rcm = bytearray(w * h * 3)
    rcm[0::3] = r_ch.translate(_hash_tbl(11))
    rcm[1::3] = g_ch.translate(_hash_tbl(29))
    rcm[2::3] = b_ch.translate(_hash_tbl(47))
    rcm_bytes = bytes(rcm)
    rcm_png = _encode_png(w, h, rcm_bytes, color_type=2)
    files.append(("plane_random_colormap.png", rcm_png))
    sheet_tiles.append(("random_colormap", rcm_bytes, 3))

    # 3) RGB Bit-0 composite (LSB visual)
    b0_tbl = bytes(255 if (i & 1) else 0 for i in range(256))
    lsb_rgb = bytearray(w * h * 3)
    lsb_rgb[0::3] = r_ch.translate(b0_tbl)
    lsb_rgb[1::3] = g_ch.translate(b0_tbl)
    lsb_rgb[2::3] = b_ch.translate(b0_tbl)
    lsb_bytes = bytes(lsb_rgb)
    lsb_png = _encode_png(w, h, lsb_bytes, color_type=2)
    files.append(("plane_rgb_lsb.png", lsb_png))
    sheet_tiles.append(("rgb_lsb", lsb_bytes, 3))
    ocr_candidates.append(("RGB LSB", lsb_png))

    # 3b) Channel XOR (R ^ G ^ B) & Color Inversion
    xor_gray = bytes(r_ch[i] ^ g_ch[i] ^ b_ch[i] for i in range(w * h))
    xor_png = _encode_png(w, h, xor_gray, color_type=0)
    files.append(("plane_xor_rgb.png", xor_png))
    sheet_tiles.append(("xor_rgb", xor_gray, 1))
    ocr_candidates.append(("RGB XOR", xor_png))

    inv_tbl = bytes(255 - i for i in range(256))
    inv_rgb = bytearray(w * h * 3)
    inv_rgb[0::3] = r_ch.translate(inv_tbl)
    inv_rgb[1::3] = g_ch.translate(inv_tbl)
    inv_rgb[2::3] = b_ch.translate(inv_tbl)
    files.append(("plane_inverted.png", _encode_png(w, h, bytes(inv_rgb), color_type=2)))

    # 4) Individual bit-planes (skip completely constant all-0/all-255 planes)
    bit_range = range(8) if force else range(3)
    ch_specs: list[tuple[str, bytes]] = [("R", r_ch), ("G", g_ch), ("B", b_ch)]
    if a_ch is not None and a_hi > a_lo:
        a_str = _stretch(a_ch, a_lo, a_hi)
        files.append(("plane_alpha.png", _encode_png(w, h, a_str, color_type=0)))
        if len(sheet_tiles) < 9:
            sheet_tiles.append(("alpha", a_str, 1))
        ch_specs.append(("A", a_ch))

    for bit in bit_range:
        mask = 1 << bit
        btbl = bytes(255 if (i & mask) else 0 for i in range(256))
        for cname, ch in ch_specs:
            plane = ch.translate(btbl)
            if plane[0] == 0 and 255 not in plane:
                continue
            if plane[0] == 255 and 0 not in plane:
                continue
            png_bytes = _encode_png(w, h, plane, color_type=0)
            files.append((f"plane_{cname}{bit}.png", png_bytes))
            if len(sheet_tiles) < 9:
                sheet_tiles.append((f"{cname}{bit}", plane, 1))
            if bit == 0 and cname in ("R", "G", "B"):
                ocr_candidates.append((f"{cname}0 plane", png_bytes))

    # 5) 3x3 Stegsolve contact sheet (put first so it is easy to spot)
    sheet_png = _make_contact_sheet(sheet_tiles, w, h)
    if sheet_png:
        files.insert(0, ("plane_sheet.png", sheet_png))

    reasons: list[str] = []
    if is_dark:
        reasons.append(f"dark image (max RGB={max(r_hi, g_hi, b_hi)}/255)")
    elif is_low_contrast:
        reasons.append(f"low-contrast image (span={max(r_hi - r_lo, g_hi - g_lo, b_hi - b_lo)}/255)")
    if has_hidden_alpha:
        reasons.append(f"variable Alpha channel ({a_lo}..{a_hi})")
    if not reasons:
        reasons.append("Stegsolve plane extraction requested (-p)")

    summary = (
        f"Generated {len(files)} Stegsolve view(s) in memory ({', '.join(reasons)}) — "
        f"run with -x or -X /tmp/planes to save & view plane_sheet.png"
    )
    findings.append(ImageFinding(f"{img_type} Visual Stegsolve", Result(summary.encode("utf-8"), (), 1.0, True)))

    # 6) Auto-OCR on top visual planes if tesseract is available
    if shutil.which("tesseract"):
        seen_ocr: set[bytes] = set()
        for lbl, pbytes in ocr_candidates[:5]:
            if deadline is not None and time.monotonic() > deadline:
                break
            ocr_out = _run_ocr_on_bytes(pbytes, ".png")
            if not ocr_out:
                continue
            s_ocr = ocr_out.decode("utf-8", errors="ignore").strip()
            m_flag = FLAG_RE.search(s_ocr)
            if m_flag:
                val = m_flag.group(0).encode("utf-8")
                if val not in seen_ocr:
                    seen_ocr.add(val)
                    findings.append(ImageFinding(f"{img_type} Stegsolve ({lbl}) → OCR", Result(val, (), 0.98, True)))
                break
            elif len(s_ocr) >= 4 and text_score(ocr_out) >= MEANINGFUL:
                val = s_ocr.encode("utf-8")
                if val not in seen_ocr:
                    seen_ocr.add(val)
                    findings.append(ImageFinding(f"{img_type} Stegsolve ({lbl}) → OCR", Result(val, (), text_score(val), True)))
    else:
        notices.append("Tip: install tesseract-ocr to auto-read hidden text inside Stegsolve visual planes.")

    return findings, files, notices


def solve_image(
    data: bytes,
    key: str | None = None,
    filepath: str | None = None,
    max_depth: int = MAX_DEPTH,
    timeout: float = TIMEOUT,
    wordlist: str | None = None,
    visual_planes: bool = False,
    _depth: int = 0,
) -> tuple[str, list[ImageFinding], list[str], list[tuple[str, bytes]]]:
    _meta_cache: dict[bytes, Result | None] = {}
    _meta_decode_count = [0]
    _seen_finding_keys: set[tuple[str, bytes]] = set()
    img_type = detect_image_type(data) or "IMAGE"
    deadline = time.monotonic() + timeout
    findings: list[ImageFinding] = []
    notices: list[str] = []
    extracted_files: list[tuple[str, bytes]] = []
    seen_outputs: set[bytes] = set()
    missing_steghide = False

    repaired_info = _repair_corrupted_image(data)
    if repaired_info is not None:
        rep_type, rep_bytes, rep_desc = repaired_info
        data = rep_bytes
        img_type = rep_type
        base_name = os.path.basename(filepath) if filepath else f"image.{rep_type.lower()}"
        if not base_name.lower().endswith(f".{rep_type.lower()}"):
            base_name = f"{base_name}.{rep_type.lower()}"
        rep_name = f"repaired_{base_name}"
        extracted_files.append((rep_name, rep_bytes))
        msg = f"Repaired file: {rep_name} ({len(rep_bytes)} bytes) [{rep_type} — use -x to save & view]"
        msg_b = msg.encode("utf-8")
        seen_outputs.add(msg_b)
        findings.append(ImageFinding(f"{rep_type} Header Repair ({rep_desc})", Result(msg_b, (), 1.0, True)))
        ocr_out = _run_ocr_on_bytes(rep_bytes, f".{rep_type.lower()}")
        if ocr_out:
            ocr_s = ocr_out.decode("utf-8", errors="ignore")
            m_flag = FLAG_RE.search(ocr_s)
            ocr_val = m_flag.group(0).encode("utf-8") if m_flag else ocr_out
            if ocr_val not in seen_outputs:
                seen_outputs.add(ocr_val)
                findings.append(ImageFinding(f"{rep_type} OCR (tesseract)", Result(ocr_val, (), 0.95, True)))

    def _record(
        source: str,
        payload: bytes,
        allow_plain_meta: bool = False,
        strict: bool = False,
        budget: float = 3.5,
    ):
        nonlocal _meta_decode_count
        if not payload or time.monotonic() > deadline:
            return
        if allow_plain_meta:
            try:
                s_chk = payload.decode("utf-8").strip()
            except UnicodeDecodeError:
                s_chk = ""
            if s_chk and _BOILERPLATE_META.match(s_chk) and not FLAG_RE.search(s_chk):
                return

        res = solve(
            payload,
            key=key,
            deadline=min(deadline, time.monotonic() + budget),
            max_depth=max_depth,
            timeout=timeout,
        )
        if res and res.confident:
            out_norm = res.data.strip()
            if out_norm in seen_outputs:
                return
            if strict and not res.chain and len(out_norm) < 8 and not FLAG_RE.search(out_norm.decode("utf-8", "ignore")):
                return
            seen_outputs.add(out_norm)
            findings.append(ImageFinding(source, res))
        elif allow_plain_meta and _is_text(payload):
            s_val = payload.decode("utf-8", "replace").strip()
            if len(s_val) >= 3 and not _BOILERPLATE_META.match(s_val):
                out_norm = s_val.encode("utf-8")
                if out_norm not in seen_outputs:
                    seen_outputs.add(out_norm)
                    findings.append(ImageFinding(source, Result(out_norm, (), text_score(out_norm), True)))
        elif res and not strict and res.chain and res.score >= 0.30:
            out_norm = res.data.strip()
            if out_norm not in seen_outputs:
                seen_outputs.add(out_norm)
                findings.append(ImageFinding(source, res))

    def _inspect_embedded_item(src: str, fname: str | None, payload: bytes):
        if not payload:
            return
        if fname:
            extracted_files.append((fname, payload))
            # Always record the discovered embedded filename if it came from an archive/stego tool
            if any(src.startswith(p) for p in ("Embedded RAR", "Embedded ZIP", "Embedded 7z", "steghide")):
                info_line = f"Extracted file: {fname} ({len(payload)} bytes)"
                child_img = detect_image_type(payload)
                if child_img:
                    info_line += f" [{child_img} image — use -x to save]"
                info_b = info_line.encode("utf-8")
                if info_b not in seen_outputs:
                    seen_outputs.add(info_b)
                    findings.append(ImageFinding(src, Result(info_b, (), 1.0, True)))

        child_img = detect_image_type(payload)
        if child_img is not None and _depth < 2 and time.monotonic() < deadline:
            rem = max(1.0, deadline - time.monotonic())
            _, sub_findings, sub_notices, sub_files = solve_image(
                payload,
                key=key,
                filepath=None,
                max_depth=max_depth,
                timeout=min(rem, 8.0),
                wordlist=wordlist,
                _depth=_depth + 1,
            )
            for sf in sub_findings:
                out_norm = sf.result.data.strip()
                if out_norm not in seen_outputs:
                    seen_outputs.add(out_norm)
                    findings.append(ImageFinding(f"{src} → {sf.source}", sf.result))
            for sn in sub_notices:
                if sn not in notices:
                    notices.append(f"[{fname or child_img}] {sn}")
            extracted_files.extend(sub_files)
            return

        _record(src, payload, allow_plain_meta=True)

    meta_items: list[tuple[str, bytes]] = []
    trailing = b""
    lsb_streams: list[tuple[str, bytes]] = []

    if img_type == "PNG":
        meta_items, trailing = _extract_png_parts(data)
        decoded = _png_decode_pixels(data)
        if decoded:
            ch_bytes, w, h, declared_h, bpp, anomalies, unused_idat = decoded
            notices.extend(anomalies)
            if unused_idat and unused_idat.strip(b"\x00"):
                _record("PNG IDAT trailing stream", unused_idat.strip(b"\x00"), allow_plain_meta=False)
            if h > declared_h:
                rep_png = _repair_png_ihdr_height(data, h)
                if rep_png:
                    extracted_files.append(("repaired_height.png", rep_png))
                    msg = f"Repaired PNG height: {w}x{declared_h} -> {w}x{h} (saved as repaired_height.png with -x)"
                    msg_b = msg.encode("utf-8")
                    if msg_b not in seen_outputs:
                        seen_outputs.add(msg_b)
                        findings.append(ImageFinding("PNG IHDR Height Repair", Result(msg_b, (), 1.0, True)))
                    ocr_out = _run_ocr_on_bytes(rep_png, ".png")
                    if ocr_out:
                        ocr_s = ocr_out.decode("utf-8", errors="ignore")
                        m_flag = FLAG_RE.search(ocr_s)
                        ocr_val = m_flag.group(0).encode("utf-8") if m_flag else ocr_out
                        if ocr_val not in seen_outputs:
                            seen_outputs.add(ocr_val)
                            findings.append(ImageFinding("PNG Hidden-Rows OCR (tesseract)", Result(ocr_val, (), 0.95, True)))
                hidden_pix = ch_bytes[declared_h * w * bpp:]
                if hidden_pix:
                    lsb_streams.extend(_build_pixel_lsb_streams("PNG Hidden-Rows", hidden_pix, w, h - declared_h, bpp))
            lsb_streams.extend(_build_pixel_lsb_streams("PNG", ch_bytes, w, h, bpp))
    elif img_type == "JPEG":
        meta_items, trailing = _extract_jpeg_parts(data)
    elif img_type == "GIF":
        meta_items, trailing = _extract_gif_parts(data)
    elif img_type == "BMP":
        lsb_streams, trailing = _extract_bmp_parts(data)
    elif img_type == "WEBP":
        meta_items, trailing = _extract_webp_parts(data)
    elif img_type == "TIFF":
        meta_items = _parse_tiff_exif(data)
    elif img_type == "SVG":
        meta_items = _extract_svg_parts(data)
    elif data.startswith(b"\x7fELF"):
        for seg in _extract_elf_strings(data):
            _record("ELF strings", seg, allow_plain_meta=True, strict=False, budget=1.0)

    for src, payload in meta_items:
        _record(src, payload, allow_plain_meta=True)

    if trailing and trailing.strip(b"\x00\r\n\t "):
        t_clean = trailing.strip(b"\x00")
        if not t_clean.startswith((b"PK\x03\x04", b"Rar!\x1a\x07", b"7z\xbc\xaf\x27\x1c", b"\x89PNG\r\n\x1a\n", b"\xff\xd8\xff", b"%PDF-")):
            _record(f"{img_type} trailing data", t_clean, allow_plain_meta=True)
        for seg in _extract_trailing_strings(t_clean):
            _record(f"{img_type} trailing strings", seg, allow_plain_meta=True, strict=False, budget=1.0)

    carved_payloads, carved_notices = _carve_embedded_files(data, trailing, img_type, key, wordlist=wordlist)
    notices.extend(carved_notices)
    for src, fname, payload in carved_payloads:
        _inspect_embedded_item(src, fname, payload)

    for ch_label, stream in lsb_streams:
        for bits_per_ch, btag in ((1, ""), (2, " [2-bit]")):
            if bits_per_ch == 2 and ("-channel" in ch_label or "YX" in ch_label or "BGR" in ch_label):
                continue
            for msb, otag in ((True, ""), (False, " [LSB-first]")):
                if not msb and bits_per_ch == 2:
                    continue
                for cand in _lsb_candidates(stream, bits_per_ch=bits_per_ch, msb_first=msb):
                    if len(set(cand[:64])) < 4 and not _is_magic(cand):
                        continue
                    _record(f"{ch_label}{btag}{otag}", cand, allow_plain_meta=False, strict=True, budget=0.45)

    if filepath:
        ext_payloads, ext_notices = _run_optional_external_tools(
            filepath, img_type, key, wordlist=wordlist, deadline=deadline
        )
        for n in ext_notices:
            if n == "__MISSING_STEGHIDE__":
                missing_steghide = True
            else:
                notices.append(n)
        for src, fname, payload in ext_payloads:
            _inspect_embedded_item(src, fname, payload)

    for m in FLAG_BYTES_RE.finditer(data):
        _record(f"{img_type} raw strings", m.group(0), allow_plain_meta=False, strict=True, budget=0.8)
    for m in _B64_FLAG_PREFIX_RE.finditer(data):
        _record(f"{img_type} raw Base64 scan", m.group(0), allow_plain_meta=False, strict=True, budget=0.8)
    for m in _HEX_FLAG_PREFIX_RE.finditer(data):
        _record(f"{img_type} raw Hex scan", m.group(0), allow_plain_meta=False, strict=True, budget=0.8)

    if _depth == 0 and img_type in ("PNG", "BMP", "JPEG", "GIF", "WEBP", "TIFF") and time.monotonic() < deadline:
        vis_findings, vis_files, vis_notices = _analyze_visual_planes(
            data, img_type, force=visual_planes, deadline=deadline
        )
        for vf in vis_findings:
            norm = vf.result.data.strip()
            if norm not in seen_outputs:
                seen_outputs.add(norm)
                findings.append(vf)
        extracted_files.extend(vis_files)
        notices.extend(vis_notices)

    if missing_steghide and not findings and _depth == 0:
        notices.append(
            f"steghide is not installed — JPEG/BMP DCT steganography could not be checked "
            f"(install via distrobox / dnf / apt and re-run peel)."
        )

    _dedup_keys: set[tuple[str, bytes]] = set()
    _dedup_findings: list[ImageFinding] = []
    for _f in findings:
        _k = (_f.source, _f.result.data)
        if _k not in _dedup_keys:
            _dedup_keys.add(_k)
            _dedup_findings.append(_f)
    findings = _dedup_findings

    return img_type, findings, notices, extracted_files


_ELF_NOISE_RE = re.compile(
    r"(?i)^(?:/lib|/usr|gcc:|glibc_|__libc|__gmon|__cxa|frame_dummy|deregister_tm|register_tm|"
    r"completed\.|\.text|\.rodata|\.data|\.bss|\.symtab|\.strtab|\.shstrtab|\.comment|\.note|"
    r"crtstuff|init\.c|ld-linux|libc\.so|libstdc|gnu_eh_frame|stack_chk|abi-tag)"
)
_HTTP_AUTH_RE = re.compile(rb"Authorization:\s*Basic\s+([A-Za-z0-9+/=]{4,256})", re.IGNORECASE)


def solve_binary(
    data: bytes,
    key: str | None = None,
    filepath: str | None = None,
    max_depth: int = MAX_DEPTH,
    timeout: float = TIMEOUT,
    wordlist: str | None = None,
) -> tuple[str, list[ImageFinding], list[str], list[tuple[str, bytes]]]:
    bin_type = detect_binary_type(data) or "BINARY"
    deadline = time.monotonic() + timeout
    findings: list[ImageFinding] = []
    notices: list[str] = []
    extracted_files: list[tuple[str, bytes]] = []
    seen_outputs: set[bytes] = set()

    def _add_finding(source: str, payload: bytes, decode: bool = True, budget: float = 1.5):
        if not payload or time.monotonic() > deadline:
            return
        if decode:
            res = solve(
                payload,
                key=key,
                deadline=min(deadline, time.monotonic() + budget),
                max_depth=max_depth,
                timeout=timeout,
            )
            if res and res.confident:
                norm = res.data.strip()
                if norm not in seen_outputs:
                    seen_outputs.add(norm)
                    findings.append(ImageFinding(source, res))
                return
        norm = payload.strip()
        if norm and norm not in seen_outputs:
            seen_outputs.add(norm)
            findings.append(ImageFinding(source, Result(norm, (), text_score(norm), True)))

    # 1) Direct ASCII flag matches
    for m in FLAG_BYTES_RE.finditer(data):
        _add_finding(f"{bin_type} strings", m.group(0), decode=False)

    # 2) UTF-16LE flag matches (common in PE / Windows binaries)
    try:
        u16 = data.decode("utf-16-le", errors="ignore")
        for m in FLAG_RE.finditer(u16):
            _add_finding(f"{bin_type} UTF-16 strings", m.group(0).encode("utf-8"), decode=False)
    except Exception:
        pass

    # 3) Encoded Base64 / Hex flag signatures
    for m in _B64_FLAG_PREFIX_RE.finditer(data):
        _add_finding(f"{bin_type} Base64 scan", m.group(0), decode=True, budget=1.0)
    for m in _HEX_FLAG_PREFIX_RE.finditer(data):
        _add_finding(f"{bin_type} Hex scan", m.group(0), decode=True, budget=1.0)

    # 4) PCAP / PCAPNG HTTP Basic Auth & credential lines
    if bin_type in ("PCAP", "PCAPNG"):
        for m in _HTTP_AUTH_RE.finditer(data):
            tok = m.group(1)
            decoded_basic = None
            try:
                pad = b"=" * (-len(tok) % 4)
                raw_cred = base64.b64decode(tok + pad, validate=True)
                if raw_cred and _is_text(raw_cred) and b":" in raw_cred:
                    decoded_basic = raw_cred.strip()
            except Exception:
                pass
            if decoded_basic is not None:
                if decoded_basic not in seen_outputs:
                    seen_outputs.add(decoded_basic)
                    findings.append(ImageFinding(f"{bin_type} HTTP Basic Auth", Result(decoded_basic, ("Base64",), 0.90, True)))
            else:
                _add_finding(f"{bin_type} HTTP Basic Auth", tok, decode=True, budget=1.0)
        for m in re.finditer(rb"(?i)(?:flag|secret|password|pass|user)\s*[:=]\s*[\x20-\x7e]{3,120}", data):
            seg = m.group(0).strip()
            if len(seg) <= 128:
                _add_finding(f"{bin_type} payload match", seg, decode=False)

    # 5) Check embedded archives (ZIP/RAR) inside binary/PCAP
    carved_payloads, carved_notices = _carve_embedded_files(data, data, bin_type, key, wordlist=wordlist)
    notices.extend(carved_notices)
    for src_lbl, fname, payload in carved_payloads:
        if fname:
            extracted_files.append((fname, payload))
        _add_finding(f"{bin_type} → {src_lbl}", payload, decode=True, budget=1.5)

    # 6) Fallback for ELF/PE if no direct flag found: look for curly-brace tokens
    if not findings and bin_type in ("ELF", "PE", "Mach-O"):
        for m in re.finditer(rb"[\x20-\x7e]{6,160}", data):
            seg = m.group(0).strip()
            s = seg.decode("ascii", errors="ignore")
            if _ELF_NOISE_RE.match(s):
                continue
            if "{" in s and "}" in s and re.search(r"[A-Za-z0-9_]{3,}\{[^\}]{3,}\}", s):
                _add_finding(f"{bin_type} token", seg, decode=True, budget=0.8)
                if len(findings) >= 10:
                    break

    return bin_type, findings, notices, extracted_files


def detect_archive_type(data: bytes) -> str | None:
    if len(data) < 6:
        return None
    if data.startswith(b"PK\x03\x04"):
        return "ZIP"
    if data.startswith(b"Rar!\x1a\x07"):
        return "RAR"
    if data.startswith(b"7z\xbc\xaf\x27\x1c"):
        return "7Z"
    return None


def solve_archive(
    data: bytes,
    key: str | None = None,
    max_depth: int = MAX_DEPTH,
    timeout: float = TIMEOUT,
    wordlist: str | None = None,
) -> tuple[str, list[ImageFinding], list[str], list[tuple[str, bytes]]]:
    arch_type = detect_archive_type(data) or "ARCHIVE"
    deadline = time.monotonic() + timeout
    findings: list[ImageFinding] = []
    extracted_files: list[tuple[str, bytes]] = []
    seen_outputs: set[bytes] = set()

    carved_payloads, notices = _carve_embedded_files(data, data, arch_type, key, wordlist=wordlist)
    for src_lbl, fname, payload in carved_payloads:
        if not payload or time.monotonic() > deadline:
            continue
        if fname:
            extracted_files.append((fname, payload))
            info_b = f"Extracted file: {fname} ({len(payload)} bytes)".encode("utf-8")
            if info_b not in seen_outputs:
                seen_outputs.add(info_b)
                findings.append(ImageFinding(src_lbl, Result(info_b, (), 1.0, True)))

        child_img = detect_image_type(payload)
        if child_img is not None:
            rem = max(1.0, deadline - time.monotonic())
            _, sub_findings, sub_notices, sub_files = solve_image(
                payload, key=key, max_depth=max_depth, timeout=min(rem, 8.0), wordlist=wordlist, _depth=1
            )
            for sf in sub_findings:
                norm = sf.result.data.strip()
                if norm not in seen_outputs:
                    seen_outputs.add(norm)
                    findings.append(ImageFinding(f"{src_lbl} → {sf.source}", sf.result))
            notices.extend(sub_notices)
            extracted_files.extend(sub_files)
            continue

        res = solve(payload, key=key, deadline=min(deadline, time.monotonic() + 3.0), max_depth=max_depth, timeout=timeout)
        if res and (res.confident or (res.chain and res.score >= 0.30)):
            norm = res.data.strip()
            if norm not in seen_outputs:
                seen_outputs.add(norm)
                findings.append(ImageFinding(src_lbl, res))
        elif _is_text(payload):
            norm = payload.strip()
            if norm and norm not in seen_outputs:
                seen_outputs.add(norm)
                findings.append(ImageFinding(src_lbl, Result(norm, (), text_score(norm), True)))

    return arch_type, findings, notices, extracted_files


# ─── CLI presentation ────────────────────────────────────────────────────────

_TTY = getattr(sys.stdout, "isatty", lambda: False)() and not os.environ.get("NO_COLOR")
_C = (lambda code: f"\033[{code}m") if _TTY else (lambda _: "")
DIM, BOLD, CYAN, GREEN, YELLOW, RED, RESET = (
    _C("2"), _C("1"), _C("36"), _C("32"), _C("33"), _C("31"), _C("0")
)

_FILE_EXT_RE = re.compile(
    r"(?i)\.(?:png|jpe?g|gif|bmp|webp|tiff?|svg|ico|zip|rar|7z|gz|bz2|xz|pdf|elf|exe|dll|so|pcap|pcapng|cap|wav|ogg|txt|bin|dat|enc|ctf|out|raw|hex|b64)$"
)


@dataclass
class CLIArgs:
    text_arg: str | None = None
    key: str | None = None
    wordlist: str | None = None
    save_path: str | None = None
    extract_dir: str | None = None
    planes: bool = False
    use_clip: bool = False
    force_file: bool = False
    quiet: bool = False
    as_json: bool = False
    max_depth: int = MAX_DEPTH
    timeout: float = TIMEOUT


def _usage() -> None:
    print(f"""{BOLD}peel{RESET} {VERSION} — automatic multi-layer encoding, cipher & image stego decoder

{BOLD}Usage:{RESET}
  peel <text | text:key | file>            Decode string, file, or image (PNG/JPEG/GIF/BMP/WebP/SVG)
  peel -k <key> <text | file>              Decode with explicit key / ZIP-RAR password / steghide pass
  peel -w <wordlist> <image>               Crack steghide / ZIP / RAR password with a wordlist
  peel -x <image>                          Extract all carved/embedded files to ./peel_extracted
  peel -X <dir> <image>                    Extract carved/embedded files to a custom directory
  peel -f <file>                           Explicitly read input from a file or image
  peel -a                                  Decode from clipboard (wl-paste/xclip/xsel/pbpaste/PowerShell)
  peel -o <out> <text|file>                Decode and write output to file
  peel -s <text|file> <out>                Decode and save output to file (legacy positional syntax)
  echo <text> | peel [-k <key>]            Read from stdin
  peel                                     Interactive paste mode (supports multi-line text)

{BOLD}Flags:{RESET}
  -k, --key <key>                          Explicit key (Vigenère, Beaufort, Autokey, XOR, RC4, ZIP/RAR, steghide)
  -w, --wordlist <path>                    Wordlist for steghide / password-protected ZIP & RAR archives
  -p, --planes                             Stegsolve mode: generate bit-planes, auto-contrast & colormap
  -x, --extract                            Save all carved/embedded files to ./peel_extracted
  -X, --extract-dir <dir>                  Save all carved/embedded files to <dir>
  -f, --file <path>                        Read ciphertext or image from file
  -a, --clipboard                          Read input from clipboard
  -o, --output <path>                      Write decoded output to file
  -s <text|file> <out>                     Save decoded output to file
  -q, --quiet                              Print decoded output only (suppress chain/banners)
  --json                                   Emit machine-readable JSON output
  --max-depth <1-16>                       Maximum multi-layer decoding depth (default: {MAX_DEPTH})
  --timeout <sec>                          Solver timeout in seconds (default: {TIMEOUT:g})
  -V, --version                            Show version
  -h, --help                               Show this help

{BOLD}Image Steganography Engine:{RESET}
  PNG/JPEG/GIF/BMP/WebP/TIFF/SVG: EXIF, XMP, IPTC, comments, custom PNG chunks, IHDR CRC &
  hidden-row check, trailing EOF & string carving, pure-Python ZIP & RAR4/RAR5 extraction,
  recursive nested PNG/JPEG inspection, 1/2-bit LSB, Base64/Hex flag hunter, plus steghide,
  outguess & zbarimg (QR) if installed.""")


def _clipboard_read() -> str:
    cmds: list[list[str]] = [
        ["wl-paste", "-n"],
        ["xclip", "-o", "-selection", "clipboard"],
        ["xsel", "-ob"],
        ["pbpaste"],
        ["powershell", "-NoProfile", "-Command", "Get-Clipboard"],
        ["pwsh", "-NoProfile", "-Command", "Get-Clipboard"],
    ]
    for cmd in cmds:
        if shutil.which(cmd[0]):
            try:
                return subprocess.check_output(cmd, text=True, stderr=subprocess.DEVNULL)
            except subprocess.CalledProcessError:
                continue
    sys.exit(f"{RED}[-]{RESET} No clipboard tool found (install wl-clipboard, xclip, xsel, or PowerShell).")


def _interactive_read() -> str:
    print(f"{DIM}Paste text or enter file path (Ctrl+D or 2x Enter to decode):{RESET}", file=sys.stderr)
    lines: list[str] = []
    blanks = 0
    while True:
        try:
            line = input()
        except EOFError:
            break
        if line == "":
            blanks += 1
            if blanks >= 2 and lines:
                lines.pop()
                break
        else:
            blanks = 0
        lines.append(line)
    return "\n".join(lines).strip()


def _looks_like_path(s: str) -> bool:
    if "\n" in s or " " in s:
        return False
    if s.startswith(("/", "./", "../", "~/")):
        return True
    return _FILE_EXT_RE.search(s) is not None


def _suggest_file_location(filename: str) -> str | None:
    base = os.path.basename(filename)
    home = os.path.expanduser("~")
    for folder in ("Downloads", "İndirilenler", "Desktop", "Masaüstü", "Pictures", "Resimler"):
        cand = os.path.join(home, folder, base)
        if os.path.isfile(cand):
            return cand
    return None


def _split_inline_key(raw: str) -> tuple[str, str | None]:
    if ":" not in raw or "\n" in raw:
        return raw, None
    if detect_hash(raw, structured_only=True) is not None:
        return raw, None
    if re.match(r"^[A-Za-z][A-Za-z0-9+.\-]*://", raw):
        return raw, None
    body, cand = raw.rsplit(":", 1)
    if not body or not cand or not re.fullmatch(r"[A-Za-z0-9_.\-]{1,64}", cand):
        return raw, None
    expanded = os.path.expanduser(body.strip("'\""))
    if os.path.isfile(expanded) or _looks_like_path(expanded):
        return body, cand
    if body.lower().endswith(("http", "https", "ftp")):
        return raw, None
    if re.fullmatch(r"[0-9a-fA-F:]+", raw) and len(cand) == 2:
        return raw, None
    if text_score(body.encode("utf-8")) >= MEANINGFUL:
        return raw, None
    return body, cand


def _parse_args(argv: list[str]) -> CLIArgs:
    args = CLIArgs()
    legacy_save = False
    expanded_argv: list[str] = []
    for tok in argv:
        if len(tok) > 2 and tok.startswith("-") and not tok.startswith("--") and set(tok[1:]) <= set("pxqa"):
            expanded_argv.extend(f"-{ch}" for ch in tok[1:])
        else:
            expanded_argv.append(tok)
    argv = expanded_argv

    pos: list[str] = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ("-h", "--help"):
            _usage()
            sys.exit(0)
        elif a in ("-V", "--version"):
            print(f"peel {VERSION}")
            sys.exit(0)
        elif a in ("-a", "--clipboard"):
            args.use_clip = True
        elif a in ("-q", "--quiet"):
            args.quiet = True
        elif a == "--json":
            args.as_json = True
        elif a in ("-p", "--planes"):
            args.planes = True
        elif a in ("-x", "--extract"):
            args.extract_dir = "peel_extracted"
        elif a in ("-X", "--extract-dir"):
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            args.extract_dir = argv[i + 1]
            i += 1
        elif a in ("-w", "--wordlist"):
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            wl = os.path.expanduser(argv[i + 1])
            if not os.path.isfile(wl):
                sys.exit(f"{RED}[-]{RESET} Wordlist not found: {wl}")
            args.wordlist = wl
            i += 1
        elif a == "-s":
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing output file for -s (Usage: peel -s <text|file> <output_file>)")
            if args.save_path is not None or legacy_save:
                sys.exit(f"{RED}[-]{RESET} Output file specified more than once.")
            legacy_save = True
        elif a in ("-o", "--output"):
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            if args.save_path is not None or legacy_save:
                sys.exit(f"{RED}[-]{RESET} Output file specified more than once.")
            args.save_path = argv[i + 1]
            i += 1
        elif a in ("-k", "--key"):
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            args.key = argv[i + 1]
            i += 1
        elif a in ("-f", "--file"):
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            args.force_file = True
            pos.append(argv[i + 1])
            i += 1
        elif a == "--max-depth":
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            try:
                val = int(argv[i + 1])
                if not 1 <= val <= 16:
                    raise ValueError
            except ValueError:
                sys.exit(f"{RED}[-]{RESET} --max-depth must be an integer between 1 and 16.")
            args.max_depth = val
            i += 1
        elif a == "--timeout":
            if i + 1 >= len(argv):
                sys.exit(f"{RED}[-]{RESET} Missing value for {a}")
            try:
                val = float(argv[i + 1])
                if not 0.5 <= val <= 300.0:
                    raise ValueError
            except ValueError:
                sys.exit(f"{RED}[-]{RESET} --timeout must be a number between 0.5 and 300.")
            args.timeout = val
            i += 1
        elif a == "--":
            pos.extend(argv[i + 1:])
            break
        elif re.fullmatch(r"-(?:[A-Za-z]|-[A-Za-z][A-Za-z0-9\-]*)", a):
            sys.exit(f"{RED}[-]{RESET} Unknown option: {a} (use --help for usage)")
        else:
            pos.append(a)
        i += 1

    if legacy_save:
        if len(pos) >= 2:
            args.save_path = pos.pop()
        elif len(pos) == 1 and (args.use_clip or not getattr(sys.stdin, "isatty", lambda: False)()):
            args.save_path = pos.pop()
        else:
            sys.exit(f"{RED}[-]{RESET} Usage: peel -s <text|file> <output_file>")

    if args.planes and args.extract_dir is None and not args.as_json and not args.quiet:
        args.extract_dir = "peel_planes"
    args.text_arg = " ".join(pos) if pos else None
    return args


def _save_extracted_files(extract_dir: str, extracted_files: list[tuple[str, bytes]]) -> list[str]:
    saved: list[str] = []
    if not extracted_files:
        return saved
    os.makedirs(extract_dir, exist_ok=True)
    used_names: set[str] = set()
    for raw_name, content in extracted_files:
        safe = os.path.basename(raw_name.replace("\\", "/")) or "extracted.bin"
        base, ext = os.path.splitext(safe)
        cand = safe
        idx = 1
        while cand in used_names:
            cand = f"{base}_{idx}{ext}"
            idx += 1
        used_names.add(cand)
        out_path = os.path.join(extract_dir, cand)
        with open(out_path, "wb") as fp:
            fp.write(content)
        saved.append(out_path)
    return saved


def _render_image_results(
    img_type: str,
    findings: list[ImageFinding],
    notices: list[str],
    extracted_files: list[tuple[str, bytes]],
    args: CLIArgs,
) -> int:
    saved_carved: list[str] = []
    if args.extract_dir and extracted_files:
        saved_carved = _save_extracted_files(args.extract_dir, extracted_files)

    if args.save_path and findings:
        out_data = b"\n\n".join(f.result.data for f in findings)
        with open(args.save_path, "wb") as fp:
            fp.write(out_data)

    if args.as_json:
        payload = {
            "type": "image",
            "image_type": img_type,
            "version": VERSION,
            "findings": [
                {
                    "source": f.source,
                    "chain": list(f.result.chain),
                    "confident": f.result.confident,
                    "score": round(f.result.score, 4),
                    "output": f.result.data.decode("utf-8", errors="replace"),
                }
                for f in findings
            ],
            "extracted_files": saved_carved if saved_carved else [fn for fn, _ in extracted_files],
            "notices": notices,
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0 if findings else 1

    if not findings and not notices:
        if not args.quiet:
            print(f"{RED}[-]{RESET} No hidden or encoded data detected in {img_type} file.")
        return 1

    if args.quiet:
        if findings:
            sys.stdout.buffer.write(b"\n".join(f.result.data for f in findings))
            if getattr(sys.stdout, "isatty", lambda: False)():
                sys.stdout.buffer.write(b"\n")
            return 0
        return 1

    if not getattr(sys.stdout, "isatty", lambda: False)() and not args.save_path and len(findings) == 1:
        sys.stdout.buffer.write(findings[0].result.data)
        return 0

    hash_hints: list[str] = []
    for idx, f in enumerate(findings):
        if idx > 0:
            print()
        chain_parts = [f.source] + list(f.result.chain)
        chain_str = f" {DIM}→{RESET} ".join(f"{CYAN}{c}{RESET}" for c in chain_parts)
        tag = f"{GREEN}[+]{RESET}" if f.result.confident else f"{YELLOW}[?]{RESET}"
        print(f"{tag} {chain_str}")
        out_txt = f.result.data.decode("utf-8", errors="replace")
        print(_sanitize_tty(out_txt))
        hdet = detect_hash(out_txt)
        if hdet is not None:
            ht, hv = hdet
            hint = f"Hash detected ({ht}) — crack with: hasher {shlex.quote(hv)}"
            if hint not in hash_hints and hint not in notices:
                hash_hints.append(hint)
    notices = list(notices) + hash_hints

    for n in notices:
        print(f"{YELLOW}[!]{RESET} {n}")

    for path in saved_carved:
        print(f"{GREEN}[+]{RESET} Extracted: {path}", file=sys.stderr)

    if args.save_path and findings:
        print(f"{GREEN}[+]{RESET} Saved to {args.save_path}", file=sys.stderr)

    return 0 if findings else 1


def _sanitize_tty(text: str) -> str:
    if not getattr(sys.stdout, "isatty", lambda: False)():
        return text
    out: list[str] = []
    for ch in text:
        o = ord(ch)
        if ch in ("\n", "\t"):
            out.append(ch)
        elif o == 0x1B:
            out.append("\\x1b")
        elif o == 0x07:
            out.append("\\x07")
        elif o == 0x0D:
            out.append("\\r")
        elif o < 0x20 or o == 0x7F or (0x80 <= o <= 0x9F):
            out.append(f"\\x{o:02x}")
        else:
            out.append(ch)
    return "".join(out)


def _render_hash_result(
    hash_type: str,
    hash_value: str,
    chain: tuple[str, ...],
    args: CLIArgs,
) -> int:
    q_val = shlex.quote(hash_value)
    cmd_crack = f"hasher {q_val}"
    cmd_fmt = f"hasher --format {q_val}"

    if args.save_path:
        with open(args.save_path, "wb") as fp:
            fp.write(hash_value.encode("utf-8"))

    if args.as_json:
        payload = {
            "type": "hash",
            "version": VERSION,
            "found": True,
            "confident": True,
            "hash_type": hash_type,
            "hash": hash_value,
            "chain": list(chain),
            "suggested_command": cmd_crack,
            "identify_command": cmd_fmt,
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0

    if args.quiet:
        if chain:
            sys.stdout.buffer.write(hash_value.encode("utf-8"))
            if getattr(sys.stdout, "isatty", lambda: False)():
                sys.stdout.buffer.write(b"\n")
            return 0
        return 1

    if chain:
        chain_str = f" {DIM}→{RESET} ".join(f"{CYAN}{c}{RESET}" for c in chain)
        print(f"{GREEN}[+]{RESET} {chain_str} {DIM}→{RESET} {YELLOW}Hash detected: {hash_type}{RESET}")
        print(hash_value)
    else:
        print(f"{YELLOW}[!]{RESET} Hash detected: {CYAN}{hash_type}{RESET} — cryptographic hashes are one-way and cannot be decoded.")
    print(f"{GREEN}[*]{RESET} Crack with hasher:")
    print(f"    {cmd_crack}")
    print(f"    {cmd_fmt}")
    return 0


def main() -> int:
    args = _parse_args(sys.argv[1:])

    filepath: str | None = None
    raw_bytes: bytes | None = None
    original_raw_bytes: bytes | None = None
    key = args.key
    inline_key_used = False

    if args.use_clip:
        raw_str = _clipboard_read()
    elif args.text_arg is not None:
        raw_str = args.text_arg
    elif not getattr(sys.stdin, "isatty", lambda: False)():
        raw_bytes = sys.stdin.buffer.read(MAX_FILE_SIZE)
        raw_str = None
    else:
        raw_str = _interactive_read()

    if raw_str is not None:
        raw_str = raw_str.strip("\r\n")
        if not raw_str.strip():
            print(f"{RED}[-]{RESET} No input provided.", file=sys.stderr)
            return 2

        original_str = raw_str
        clean_orig_path = os.path.expanduser(raw_str.strip().strip("'\""))
        if not args.force_file and not os.path.isfile(clean_orig_path):
            h_struct = detect_hash(raw_str, structured_only=True)
            if h_struct is not None:
                return _render_hash_result(h_struct[0], h_struct[1], (), args)

        if key is None:
            raw_str, inline_k = _split_inline_key(raw_str.strip())
            if inline_k is not None:
                key = inline_k
                inline_key_used = True
            else:
                raw_str = original_str

        clean_path = os.path.expanduser(raw_str.strip().strip("'\""))
        if os.path.isfile(clean_path):
            size = os.path.getsize(clean_path)
            if size > MAX_FILE_SIZE:
                print(f"{RED}[-]{RESET} File too large (limit {MAX_FILE_SIZE // (1024 * 1024)} MB).", file=sys.stderr)
                return 2
            filepath = clean_path
            with open(clean_path, "rb") as f:
                raw_bytes = f.read()
        elif args.force_file or _looks_like_path(clean_path):
            print(f"{RED}[-]{RESET} File not found: {clean_path}", file=sys.stderr)
            hint = _suggest_file_location(clean_path)
            if hint:
                print(f"{YELLOW}[!]{RESET} Found matching file here: {hint}", file=sys.stderr)
            return 2
        else:
            raw_bytes = raw_str.encode("utf-8")
            if inline_key_used:
                original_raw_bytes = original_str.encode("utf-8")

    assert raw_bytes is not None
    if not raw_bytes:
        print(f"{RED}[-]{RESET} Empty input.", file=sys.stderr)
        return 2

    if detect_image_type(raw_bytes) is not None or _repair_corrupted_image(raw_bytes) is not None:
        img_type, findings, notices, extracted_files = solve_image(
            raw_bytes,
            key=key,
            filepath=filepath,
            max_depth=args.max_depth,
            timeout=args.timeout,
            wordlist=args.wordlist,
            visual_planes=args.planes,
        )
        return _render_image_results(img_type, findings, notices, extracted_files, args)

    if detect_binary_type(raw_bytes) is not None:
        bin_type, findings, notices, extracted_files = solve_binary(
            raw_bytes,
            key=key,
            filepath=filepath,
            max_depth=args.max_depth,
            timeout=args.timeout,
            wordlist=args.wordlist,
        )
        return _render_image_results(bin_type, findings, notices, extracted_files, args)

    if detect_archive_type(raw_bytes) is not None:
        arch_type, findings, notices, extracted_files = solve_archive(
            raw_bytes,
            key=key,
            max_depth=args.max_depth,
            timeout=args.timeout,
            wordlist=args.wordlist,
        )
        return _render_image_results(arch_type, findings, notices, extracted_files, args)

    if key is None and filepath is None:
        try:
            s_in = raw_bytes.decode("utf-8").strip()
            body, inline_k = _split_inline_key(s_in)
            if inline_k is not None:
                original_raw_bytes = raw_bytes
                raw_bytes, key = body.encode("utf-8"), inline_k
                inline_key_used = True
        except UnicodeDecodeError:
            pass

    res = solve(raw_bytes, key=key, max_depth=args.max_depth, timeout=args.timeout)
    if inline_key_used and original_raw_bytes is not None and (res is None or not res.confident):
        alt = solve(original_raw_bytes, key=None, max_depth=args.max_depth, timeout=args.timeout)
        if alt is not None and (res is None or (alt.confident and not res.confident) or alt.score > res.score):
            res = alt

    if res is None or not res.confident:
        if res is not None and res.chain and _is_text(res.data):
            is_clean_chain = not any(
                any(k in st for k in ("Vigenère", "Affine", "ROT18", "ROT47", "Rail Fence", "XOR"))
                for st in res.chain
            )
            if is_clean_chain:
                h_unwrapped = detect_hash(res.data.decode("utf-8", errors="ignore"))
                if h_unwrapped is not None:
                    return _render_hash_result(h_unwrapped[0], h_unwrapped[1], res.chain, args)
        orig_probe = original_raw_bytes if (inline_key_used and original_raw_bytes is not None) else raw_bytes
        if _is_text(orig_probe):
            h_direct = detect_hash(orig_probe.decode("utf-8", errors="ignore"))
            if h_direct is not None:
                return _render_hash_result(h_direct[0], h_direct[1], (), args)

    if args.save_path and res is not None:
        with open(args.save_path, "wb") as f:
            f.write(res.data)

    if args.as_json:
        payload = {
            "type": "text",
            "version": VERSION,
            "found": res is not None,
            "confident": res.confident if res else False,
            "score": round(res.score, 4) if res else 0.0,
            "chain": list(res.chain) if res else [],
            "output": res.data.decode("utf-8", errors="replace") if res else None,
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0 if res is not None else 1

    if res is None:
        if not args.quiet:
            print(f"{RED}[-]{RESET} Could not detect a known encoding or cipher.")
        return 1

    if args.save_path:
        if not args.quiet:
            chain = " → ".join(res.chain) if res.chain else "Plain text"
            print(f"{GREEN}[+]{RESET} {chain} → saved to {args.save_path}", file=sys.stderr)
        return 0

    if args.quiet or not getattr(sys.stdout, "isatty", lambda: False)():
        sys.stdout.buffer.write(res.data)
        if args.quiet and getattr(sys.stdout, "isatty", lambda: False)():
            sys.stdout.buffer.write(b"\n")
        return 0

    if not res.chain:
        print(f"{GREEN}[+]{RESET} Already plain text:")
    else:
        chain_str = f" {DIM}→{RESET} ".join(f"{CYAN}{c}{RESET}" for c in res.chain)
        tag = f"{GREEN}[+]{RESET}" if res.confident else f"{YELLOW}[?]{RESET}"
        print(f"{tag} {chain_str}")
    print(_sanitize_tty(res.data.decode("utf-8", errors="replace")))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
