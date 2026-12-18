<div align="center">

# peel

**Otomatik çok katmanlı kodlama, şifre, arşiv, binary ve görsel steganografi çözücü CLI aracı**

[![Tests](https://img.shields.io/github/actions/workflow/status/Egenes1978/peel/tests.yml?branch=main&label=Tests&logo=github)](https://github.com/Egenes1978/peel/actions/workflows/tests.yml)
![Python](https://img.shields.io/badge/Python-3.10%2B-3776AB?logo=python&logoColor=white)
![License](https://img.shields.io/github/license/Egenes1978/peel?label=License&color=007EC6)
![Platform](https://img.shields.io/badge/Platform-Linux-FCC624?logo=linux&logoColor=white)

</div>

### Çalışma Hattı

```mermaid
flowchart LR
    A["Girdi (Metin / Dosya / Pano / Stdin)"] --> B{"Tür Tespiti"}
    B --> C["Görsel Stego & Stegsolve"]
    B --> D["Arşiv & Binary / PCAP Tarama"]
    B --> E["Çok Katmanlı BFS Çözücü"]
    C --> E
    D --> E
    E --> F["İngilizce/Türkçe Dil Skoru & Flag Çıktısı"]
    E -.-> G["Hash Tespiti → hasher önerisi"]
```

### Tek Satır Kurulum

```bash
pip install git+https://github.com/Egenes1978/peel.git
```

Geliştirme kurulumu (yerel klasörden):

```bash
git clone https://github.com/Egenes1978/peel.git
cd peel
pip install -e .
```

### Öne Çıkan Özellikler

* **Sıfır zorunlu bağımlılık:** Yalnızca Python standart kütüphanesi ile çalışır; gömülü İngilizce ve Türkçe dil modeliyle doğru katmanı otomatik seçer.
* **Çok katmanlı otomatik çözme (BFS):** Base64/32/45/58/62/85/91, Hex, Binary, Morse, Brainfuck, URL/HTML/Unicode, JWT, Gzip/Zlib/Bzip2/XZ, Caesar/ROT13/18/47, Atbash, Rail Fence, Affine, tek/çok baytlı XOR, anahtarsız Vigenère kırma, zero-width ve whitespace steganografi.
* **Anahtarlı şifreler (`-k` / `metin:anahtar`):** Vigenère, Beaufort, Autokey, Repeating-Key XOR, RC4, Rail Fence, şifreli ZIP/RAR ve `steghide`.
* **Görsel steganografi ve adli analiz:** PNG/JPEG/GIF/BMP/WebP/TIFF/SVG için EXIF/XMP/IPTC/yorumlar, bozuk başlık ve PNG IHDR yükseklik onarımı, 1/2-bit LSB çıkarımı, gömülü ZIP/RAR4/RAR5/PNG/JPEG carving ve `-p` ile Stegsolve bit-plane/kontrast görünümü üretimi.
* **Binary ve PCAP tarama:** ELF, PE, Mach-O, PCAP ve PCAPNG içinden ASCII/UTF-16 flag, HTTP Basic Auth ve gömülü arşiv tespiti.
* **[hasher](https://github.com/Egenes1978/hasher) entegrasyonu:** Tek yönlü kriptografik hash (MD5, SHA, bcrypt, shadow, Kerberos vb.) tespit ettiğinde doğrudan `hasher` kırma komutunu önerir.

### Hızlı Kullanım

```bash
# Çok katmanlı metin çözme
peel "NTQ2ODY1MjA3MTc1Njk2MzZi"

# Anahtarlı çözme (-k veya metin:anahtar)
peel -k secret "cipher_text"

# Görsel analiz ve gömülü dosyaları çıkarma
peel -x suspect.png

# Stegsolve bit-plane ve kontrast katmanlarını üretme
peel -p dark_image.png

# Wordlist ile steghide / şifreli arşiv kırma
peel -w rockyou.txt image.jpg

# Pano, stdin ve JSON çıktısı
peel -a
echo "Uryyb jbeyq" | peel --json
```

<details>
<summary>İsteğe bağlı sistem araçları ve eklentiler</summary>

`peel` tek başına çalışır; ancak sistemde aşağıdaki araçlar varsa otomatik olarak devreye alır:

* `Pillow` (`pip install ".[images]"`): Tüm görsel biçimlerinde tam piksel/bit-plane çözümü
* `steghide`, `outguess`: JPEG/BMP DCT steganografi
* `tesseract`: Onarılan görseller ve Stegsolve katmanlarında otomatik OCR
* `zbarimg`: QR ve barkod okuma
* `unrar` / `7z` / `bsdtar`: Sıkıştırılmış veya parolalı gömülü RAR/7z arşivleri

</details>

---

> **Yasal Uyarı:** Bu araç yalnızca CTF yarışmaları, adli bilişim çalışmaları, yetkili güvenlik testleri ve eğitim amaçlıdır. İzinsiz sistemlerde veya yetkisiz veriler üzerinde kullanımı tamamen kullanıcının sorumluluğundadır.
