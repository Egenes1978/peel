import base64
import codecs
import struct
import zlib

import peel


def test_multilayer_base64_hex():
    secret = b"flag{secret_hidden_message}"
    encoded = base64.b64encode(secret.hex().encode("ascii"))
    res = peel.solve(encoded)
    assert res is not None and res.confident
    assert res.data == secret
    assert res.chain == ("Base64", "Hexadecimal")


def test_rot13():
    plain = "Hello world this is a secret test message"
    ct = codecs.encode(plain, "rot_13").encode("utf-8")
    res = peel.solve(ct)
    assert res is not None and res.confident
    assert res.data.decode("utf-8") == plain


def test_keyed_xor():
    plain = b"The quick brown fox jumps over the lazy dog"
    key = b"ctf"
    ct = bytes(plain[i] ^ key[i % len(key)] for i in range(len(plain)))
    res = peel.solve(ct, key="ctf")
    assert res is not None and res.confident
    assert res.data == plain


def test_hash_detection():
    md5_hello = "5d41402abc4b2a76b9719d911017c592"
    det = peel.detect_hash(md5_hello)
    assert det is not None
    assert "MD5" in det[0]
    assert det[1] == md5_hello


def test_png_text_metadata_stego():
    base_png = peel._encode_png(2, 2, bytes(2 * 2 * 3), color_type=2)
    payload = b"Comment\x00" + base64.b64encode(b"flag{secret_hidden_message}")
    chunk = (
        struct.pack(">I", len(payload))
        + b"tEXt"
        + payload
        + struct.pack(">I", zlib.crc32(b"tEXt" + payload) & 0xFFFFFFFF)
    )
    iend_pos = base_png.rfind(b"IEND") - 4
    stego_png = base_png[:iend_pos] + chunk + base_png[iend_pos:]

    img_type, findings, _, _ = peel.solve_image(stego_png)
    assert img_type == "PNG"
    assert any(f.result.data == b"flag{secret_hidden_message}" for f in findings)
