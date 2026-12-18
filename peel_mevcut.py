#!/usr/bin/env python3
"""peel — automatic multi-layer encoding, cipher & image steganography decoder."""

from __future__ import annotations

import base64
import bz2
import gzip
import html
import io
import json
import lzma
import os
import quopri
import re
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

VERSION = "0.9.0"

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
"""

WORDS = set(_ENGLISH.split()) | set(_TURKISH.split())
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
    r"(?i)\b(?:flag|ctf|thm|tryhackme|htb|crypto|picoctf|hackthebox|[a-z0-9_]{0,12}ctf)\{[ -~]{3,}\}|https?://\S+"
)
FLAG_BYTES_RE = re.compile(
    rb"(?i)\b(?:flag|ctf|thm|tryhackme|htb|crypto|picoctf|hackthebox|[a-z0-9_]{0,12}ctf)\{[ -~]{3,200}\}"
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
    folded = s.translate(_TR_FOLD).lower()
    counts = [0] * 26
    n = 0
    for ch in folded:
        o = ord(ch) - 97
        if 0 <= o < 26:
            counts[o] += 1
            n += 1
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


def text_score(data: bytes) -> float:
    n = len(data)
    if not n or n > 1_000_000:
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
        if _printable_ratio(s) < 0.95:
            return 0.0

    # Check encoded/hidden layers BEFORE FLAG_RE so URL-encoded links and zero-width
    # stego embedded in long plain text are always peeled instead of short-circuiting.
    if ESCAPE_RE.search(s):
        return 0.0
    zw_cnt = s.count("\u200b") + s.count("\u200c")
    if zw_cnt >= 8 and zw_cnt % 8 == 0:
        return 0.0
    if FLAG_RE.search(s):
        return 1.0
    if s.count("\t") >= 2 and " " not in s:
        return 0.0

    raw_tokens, dirty = _extract_clean_words(s)
    if not raw_tokens:
        return 0.0
    clean_ratio = len(raw_tokens) / (len(raw_tokens) + dirty)
    if clean_ratio < 0.50:
        return 0.0

    tokens = [t.lower() for t in raw_tokens]
    total = sum(map(len, tokens))
    if total < 3:
        return 0.0

    nonspace = sum(1 for ch in s if not ch.isspace())
    letter_frac = total / max(nonspace, 1)
    lf_scale = min(1.0, letter_frac / 0.7) * clean_ratio

    hit = 0.0
    for tok in tokens:
        if tok in WORDS:
            hit += len(tok)
        elif _SYS_WORDS and tok in _SYS_WORDS:
            hit += len(tok) * 0.92
        elif len(tok) >= 6:
            sample = tok[:500]
            hit += _coverage(sample) * (len(tok) / len(sample))
    dict_score = (hit / total) * lf_scale

    ling_score = 0.0
    stripped = s.strip()
    cp = _case_penalty(raw_tokens)
    looks_pure_hex = (len(stripped) % 2 == 0 and PURE_HEX_RE.fullmatch(stripped) is not None)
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
            chi, cnt = _chi_lang(s)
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
    if not s or len(s) < 4 or not _B58_RE.fullmatch(s):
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


def d_bacon(b: bytes):
    s = _text(b)
    if not s:
        return
    t = re.sub(r"\s+", "", s)
    if len(t) < 10 or len(t) % 5 or not re.fullmatch(r"[abAB]+", t):
        return
    bits = t.lower().replace("a", "0").replace("b", "1")
    vals = [int(bits[i:i + 5], 2) for i in range(0, len(bits), 5)]
    if max(vals) > 25:
        return
    yield "Bacon cipher", "".join(chr(65 + v) for v in vals).encode()


def d_jwt(b: bytes):
    s = _text(b)
    if not s or not re.fullmatch(r"eyJ[A-Za-z0-9_\-]+\.eyJ[A-Za-z0-9_\-]+\.[A-Za-z0-9_\-]*", s):
        return
    parts = s.split(".")
    try:
        hdr = base64.urlsafe_b64decode(parts[0] + "=" * (-len(parts[0]) % 4)).decode()
        pay = base64.urlsafe_b64decode(parts[1] + "=" * (-len(parts[1]) % 4)).decode()
    except Exception:
        return
    yield "JWT", f"Header:  {hdr}\nPayload: {pay}".encode()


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


def d_rot47(b: bytes):
    s = _text(b)
    if s:
        yield "ROT47", s.translate(_ROT47).encode()


def d_caesar(b: bytes):
    s = _text(b)
    if not s or not re.search(r"[A-Za-z]{2}", s):
        return
    scored = []
    for k in range(1, 26):
        out = s.translate(_CAESAR[(-k) % 26])
        sc = text_score(out.encode("utf-8"))
        chi, _ = _chi_lang(out)
        scored.append(((sc, -chi), k, out))
    scored.sort(reverse=True)
    emitted = set()
    for _, k, out in scored[:2]:
        emitted.add(k)
        yield ("ROT13" if k == 13 else f"Caesar cipher (shift {k})"), out.encode("utf-8")
    if 13 not in emitted:
        yield "ROT13", s.translate(_CAESAR[13]).encode("utf-8")


def d_atbash(b: bytes):
    s = _text(b)
    if s and re.search(r"[A-Za-z]{2}", s):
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


def d_rail_fence_auto(b: bytes):
    s = _text(b)
    if not s or not (8 <= len(s) <= 2048) or "\n" in s or not re.search(r"[A-Za-z]{4}", s):
        return
    best = None
    for rails in range(2, min(9, len(s))):
        out_b = _rail_fence_decode(s, rails).encode("utf-8")
        sc = text_score(out_b)
        if sc >= MEANINGFUL and (best is None or sc > best[0]):
            best = (sc, rails, out_b)
    if best is not None:
        yield f"Rail Fence (rails={best[1]})", best[2]


_XOR_TABLES = [bytes(i ^ k for i in range(256)) for k in range(256)]


def d_xor(b: bytes):
    if not 3 <= len(b) <= 4096:
        return
    best_text = None
    magic_hits = []
    for k in range(1, 256):
        out = b.translate(_XOR_TABLES[k])
        if _is_magic(out):
            magic_hits.append((k, out))
            continue
        if len(out.translate(None, PRINTABLE_BYTES)) > 0.05 * len(out):
            continue
        sc = text_score(out)
        if sc >= MEANINGFUL and (best_text is None or sc > best_text[0]):
            best_text = (sc, k, out)
    if best_text:
        yield f"XOR (single-byte key 0x{best_text[1]:02x})", best_text[2]
    for k, out in magic_hits[:2]:
        yield f"XOR (single-byte key 0x{k:02x})", out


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
    if not s or len(s) > 16384 or " " not in s:
        return
    alpha = [ord(c.lower()) - 97 for c in s if "a" <= c.lower() <= "z"]
    n = len(alpha)
    if n < 30 or _ic(alpha) >= 0.058:
        return
    max_k = min(16, n // 6) if n >= 100 else min(8, n // 5)
    if max_k < 2:
        return
    if n < 100:
        cand_klens = list(range(2, max_k + 1))
    else:
        klens = sorted(
            ((sum(_ic(alpha[i::k]) for i in range(k)) / k, k) for k in range(2, max_k + 1)),
            reverse=True,
        )
        cand_klens = [k for ic_v, k in klens[:3] if ic_v >= 0.048]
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
            q = _vig_quick_score(_vig_apply(s, shifts))
            seeds.append(((round(q, 3), -total_chi), klen, shifts))
    seeds.sort(reverse=True)

    best_overall = None
    for _, klen, shifts in seeds[:5]:
        shifts = list(shifts)
        cur_sc = _vig_quick_score(_vig_apply(s, shifts))
        for _ in range(2):
            changed = False
            for pos in range(klen):
                orig = shifts[pos]
                best_sh, best_sc = orig, cur_sc
                for sh in range(26):
                    if sh == orig:
                        continue
                    shifts[pos] = sh
                    sc = _vig_quick_score(_vig_apply(s, shifts))
                    if sc > best_sc:
                        best_sc, best_sh = sc, sh
                if best_sh != orig:
                    changed = True
                shifts[pos] = best_sh
                cur_sc = best_sc
            if not changed:
                break
        dec_b = _vig_apply(s, shifts).encode("utf-8")
        full_sc = text_score(dec_b)
        if full_sc >= 0.45:
            kstr = _canonical_key("".join(chr(x + 97) for x in shifts))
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
    (d_compress, ""), (d_jwt, ""), (d_zerowidth, ""), (d_base64, ""), (d_base32, ""),
    (d_base58, ""), (d_base85, ""), (d_hex, ""), (d_binary, ""), (d_decimal, ""),
    (d_octal, ""), (d_url, ""), (d_html, ""), (d_unicode, ""), (d_qp, ""), (d_uu, ""),
    (d_morse, ""), (d_bacon, ""),
    (d_rot47, "rot47"), (d_caesar, "caesar"), (d_atbash, "atbash"),
    (d_reverse, "reverse"), (d_rail_fence_auto, "rail"), (d_xor, "xor"),
    (d_vigenere_auto, "vigenere"),
]
BINARY_OK = {d_compress, d_xor, d_zerowidth}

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


def _candidates(node: Node, key: str | None):
    if key is not None:
        for prio, (fn, fam, bin_ok) in enumerate(KEYED_DECODERS):
            if fam == node.fam or node.classical >= MAX_CLASSICAL:
                continue
            if not node.text_ok and not bin_ok:
                continue
            for label, out in fn(node.data, key):
                yield label, fam, out, prio, True
    offset = len(KEYED_DECODERS) if key is not None else 0
    for prio, (fn, fam) in enumerate(DECODERS):
        if fam and (fam == node.fam or node.classical >= MAX_CLASSICAL):
            continue
        if not node.text_ok and fn not in BINARY_OK:
            continue
        if fn is d_xor and (node.classical > 0 or node.score >= MEANINGFUL):
            continue
        if fn is d_rail_fence_auto and node.fam == "k_rail":
            continue
        if fn is d_vigenere_auto and (key is not None or node.no_vig or node.classical > 2):
            continue
        for label, out in fn(node.data):
            yield label, fam, out, prio + offset, False


def solve(
    raw: bytes,
    key: str | None = None,
    deadline: float | None = None,
    max_depth: int = MAX_DEPTH,
    timeout: float = TIMEOUT,
) -> Result | None:
    if deadline is None:
        deadline = time.monotonic() + timeout
    root = text_score(raw)
    if key is None and root >= MEANINGFUL:
        return Result(raw, (), root, True)

    seen = {raw}
    frontier = [Node(raw, (), "", 0, root, _is_text(raw))]
    fallback: tuple[tuple, Result] | None = None

    for _ in range(max_depth):
        found: list[tuple[tuple, Result]] = []
        nxt: list[Node] = []
        for node in frontier:
            if time.monotonic() > deadline:
                break
            for label, fam, out, prio, is_keyed in _candidates(node, key):
                if not out or out in seen:
                    continue
                seen.add(out)
                chain = node.chain + (label,)
                total_prio = node.prio + prio
                sc = text_score(out)
                text_ok = _is_text(out)
                used_key = node.used_key or is_keyed

                if sc >= MEANINGFUL:
                    rank = (1 if (key is not None and used_key) else 0, round(sc, 3), -total_prio)
                    found.append((rank, Result(out, chain, sc, True)))
                    continue

                classical = node.classical + (1 if fam else 0)
                no_vig = node.no_vig or (fam not in ("", "reverse", "atbash"))

                if text_ok and (classical == 0 or (key is not None and used_key) or sc >= 0.30):
                    fb_key = (
                        1 if (key is not None and used_key) else 0,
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
        nxt.sort(key=lambda n: (-n.score, not n.used_key, n.fam != "", n.prio))
        text_nodes = [n for n in nxt if n.text_ok][:BEAM]
        bin_nodes = [n for n in nxt if not n.text_ok][:MAX_BINARY_NODES]
        frontier = text_nodes + bin_nodes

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


def _png_decode_pixels(data: bytes) -> tuple[bytes, int, int, int, list[str], bytes] | None:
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
    if len(raw) > expected_bytes + stride:
        extra_rows = (len(raw) - expected_bytes) // (stride + 1)
        anomalies.append(
            f"PNG IDAT contains ~{extra_rows} extra hidden row(s) beyond declared height={height}!"
        )
    if len(raw) < expected_bytes:
        return None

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
    return bytes(out), width, max_rows, bpp, anomalies, unused_tail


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


def _carve_embedded_files(
    data: bytes,
    trailing: bytes,
    img_type: str,
    key: str | None,
) -> tuple[list[tuple[str, bytes]], list[str]]:
    payloads: list[tuple[str, bytes]] = []
    notices: list[str] = []

    # Prioritize trailing EOF region first, then scan remaining PK\x03\x04 hits in data
    # so random PK bytes inside compressed image streams cannot shadow an appended ZIP.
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
                    pwd = key.encode("utf-8") if key else None
                    try:
                        with zf.open(info, pwd=pwd) as zfp:
                            content = zfp.read(MAX_ZIP_ENTRY_SIZE + 1)
                        if len(content) > MAX_ZIP_ENTRY_SIZE:
                            notices.append(
                                f"Embedded ZIP entry '{info.filename}' exceeded "
                                f"{MAX_ZIP_ENTRY_SIZE // (1024 * 1024)} MB while decompressing "
                                f"(possible ZIP bomb) — skipped."
                            )
                            continue
                        if content:
                            payloads.append((f"Embedded ZIP ({info.filename})", content))
                    except RuntimeError:
                        notices.append(
                            f"Embedded ZIP entry '{info.filename}' is password-protected "
                            f"(try: peel -k <password> <image>)"
                        )
                    except Exception:
                        pass
                break
        except Exception:
            continue

    if trailing and len(trailing) >= 8:
        sigs = [
            (b"\x89PNG\r\n\x1a\n", "nested PNG"),
            (b"\xff\xd8\xff", "nested JPEG"),
            (b"%PDF-", "nested PDF"),
            (b"7z\xbc\xaf\x27\x1c", "embedded 7z archive"),
            (b"Rar!\x1a\x07", "embedded RAR archive"),
        ]
        for magic, desc in sigs:
            off = trailing.find(magic)
            if off != -1:
                notices.append(
                    f"Detected {desc} inside {img_type} trailing data (+{off} bytes after EOF) — "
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
                    if out:
                        payloads.append((lbl, out))
                except Exception:
                    pass

    return payloads, notices


def _run_optional_external_tools(filepath: str, img_type: str, key: str | None) -> list[tuple[str, bytes]]:
    payloads: list[tuple[str, bytes]] = []

    if img_type in ("JPEG", "BMP") and shutil.which("steghide"):
        passphrase = key if key is not None else ""
        try:
            with tempfile.TemporaryDirectory() as td:
                out_path = os.path.join(td, "extracted")
                proc = subprocess.run(
                    ["steghide", "extract", "-sf", filepath, "-p", passphrase, "-xf", out_path, "-f"],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=5,
                )
                if proc.returncode == 0 and os.path.isfile(out_path):
                    with open(out_path, "rb") as f:
                        content = f.read(2_000_000)
                    if content:
                        lbl = f"steghide (passphrase='{passphrase}')" if passphrase else "steghide (empty passphrase)"
                        payloads.append((lbl, content))
        except Exception:
            pass

    if img_type in ("PNG", "JPEG", "GIF", "BMP", "WEBP", "TIFF") and shutil.which("zbarimg"):
        try:
            proc = subprocess.run(
                ["zbarimg", "--quiet", "--raw", filepath],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                timeout=4,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                for line in proc.stdout.splitlines():
                    line = line.strip()
                    if line:
                        payloads.append(("QR/Barcode (zbarimg)", line))
        except Exception:
            pass

    return payloads


@dataclass
class ImageFinding:
    source: str
    result: Result


def solve_image(
    data: bytes,
    key: str | None = None,
    filepath: str | None = None,
    max_depth: int = MAX_DEPTH,
    timeout: float = TIMEOUT,
) -> tuple[str, list[ImageFinding], list[str]]:
    img_type = detect_image_type(data) or "IMAGE"
    deadline = time.monotonic() + timeout
    findings: list[ImageFinding] = []
    notices: list[str] = []
    seen_outputs: set[bytes] = set()

    def _record(
        source: str,
        payload: bytes,
        allow_plain_meta: bool = False,
        strict: bool = False,
        budget: float = 3.5,
    ):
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

    meta_items: list[tuple[str, bytes]] = []
    trailing = b""
    lsb_streams: list[tuple[str, bytes]] = []

    if img_type == "PNG":
        meta_items, trailing = _extract_png_parts(data)
        decoded = _png_decode_pixels(data)
        if decoded:
            ch_bytes, w, h, bpp, anomalies, unused_idat = decoded
            notices.extend(anomalies)
            if unused_idat and unused_idat.strip(b"\x00"):
                _record("PNG IDAT trailing stream", unused_idat.strip(b"\x00"), allow_plain_meta=False)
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

    for src, payload in meta_items:
        _record(src, payload, allow_plain_meta=True)

    if trailing and trailing.strip(b"\x00\r\n\t "):
        t_clean = trailing.strip(b"\x00")
        if not t_clean.startswith(b"PK\x03\x04"):
            _record(f"{img_type} trailing data", t_clean, allow_plain_meta=False)

    carved_payloads, carved_notices = _carve_embedded_files(data, trailing, img_type, key)
    notices.extend(carved_notices)
    for src, payload in carved_payloads:
        _record(src, payload, allow_plain_meta=True)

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
        for src, payload in _run_optional_external_tools(filepath, img_type, key):
            _record(src, payload, allow_plain_meta=True)

    for m in FLAG_BYTES_RE.finditer(data):
        _record(f"{img_type} raw strings", m.group(0), allow_plain_meta=False, strict=True, budget=0.8)
    for m in _B64_FLAG_PREFIX_RE.finditer(data):
        _record(f"{img_type} raw Base64 scan", m.group(0), allow_plain_meta=False, strict=True, budget=0.8)
    for m in _HEX_FLAG_PREFIX_RE.finditer(data):
        _record(f"{img_type} raw Hex scan", m.group(0), allow_plain_meta=False, strict=True, budget=0.8)

    return img_type, findings, notices


# ─── CLI presentation ────────────────────────────────────────────────────────

_TTY = getattr(sys.stdout, "isatty", lambda: False)() and not os.environ.get("NO_COLOR")
_C = (lambda code: f"\033[{code}m") if _TTY else (lambda _: "")
DIM, BOLD, CYAN, GREEN, YELLOW, RED, RESET = (
    _C("2"), _C("1"), _C("36"), _C("32"), _C("33"), _C("31"), _C("0")
)

_FILE_EXT_RE = re.compile(
    r"(?i)\.(?:png|jpe?g|gif|bmp|webp|tiff?|svg|ico|zip|gz|bz2|xz|txt|bin|dat|enc|ctf)$"
)


@dataclass
class CLIArgs:
    text_arg: str | None = None
    key: str | None = None
    save_path: str | None = None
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
  peel -k <key> <text | file>              Decode with explicit key / ZIP password / steghide pass
  peel -f <file>                           Explicitly read input from a file or image
  peel -a                                  Decode from clipboard (wl-paste/xclip/xsel/pbpaste/PowerShell)
  peel -o <out> <text|file>                Decode and write output to file
  peel -s <text|file> <out>                Decode and save output to file (legacy positional syntax)
  echo <text> | peel [-k <key>]            Read from stdin
  peel                                     Interactive paste mode (supports multi-line text)

{BOLD}Flags:{RESET}
  -k, --key <key>                          Explicit key (Vigenère, Beaufort, Autokey, XOR, RC4, ZIP, steghide)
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
  hidden-row check, trailing EOF carving, safe embedded ZIP extraction, zsteg-style 1/2-bit LSB
  (RGB/BGR/YX/channels, MSB/LSB-first), Base64/Hex flag hunter, plus steghide & zbarimg (QR) if installed.""")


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

    args.text_arg = " ".join(pos) if pos else None
    return args


def _render_image_results(
    img_type: str,
    findings: list[ImageFinding],
    notices: list[str],
    args: CLIArgs,
) -> int:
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
            "notices": notices,
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0 if findings else 1

    if not findings and not notices:
        if not args.quiet:
            print(f"{RED}[-]{RESET} No hidden or encoded data detected in {img_type} image.")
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

    for idx, f in enumerate(findings):
        if idx > 0:
            print()
        chain_parts = [f.source] + list(f.result.chain)
        chain_str = f" {DIM}→{RESET} ".join(f"{CYAN}{c}{RESET}" for c in chain_parts)
        tag = f"{GREEN}[+]{RESET}" if f.result.confident else f"{YELLOW}[?]{RESET}"
        print(f"{tag} {chain_str}")
        print(f.result.data.decode("utf-8", errors="replace"))

    for n in notices:
        print(f"{YELLOW}[!]{RESET} {n}")

    if args.save_path and findings:
        print(f"{GREEN}[+]{RESET} Saved to {args.save_path}", file=sys.stderr)

    return 0 if findings else 1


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
        raw_str = raw_str.strip()
        if not raw_str:
            print(f"{RED}[-]{RESET} No input provided.", file=sys.stderr)
            return 2

        original_str = raw_str
        if key is None:
            raw_str, inline_k = _split_inline_key(raw_str)
            if inline_k is not None:
                key = inline_k
                inline_key_used = True

        clean_path = os.path.expanduser(raw_str.strip("'\""))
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

    if detect_image_type(raw_bytes) is not None:
        img_type, findings, notices = solve_image(
            raw_bytes,
            key=key,
            filepath=filepath,
            max_depth=args.max_depth,
            timeout=args.timeout,
        )
        return _render_image_results(img_type, findings, notices, args)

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
    print(res.data.decode("utf-8", errors="replace"))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
