#!/usr/bin/env python3
"""Generates platform icon derivatives from assets/logo.png (1086x1086 RGBA).

Outputs:
  assets/icons/hicolor/<size>x<size>/apps/quintry.png   (Linux icon theme)
  assets/quintry.ico                                    (Windows icon, PNG entries)

Resizing is area-average downscaling implemented with the standard library
only (zlib PNG codec). The original asset is never modified.
"""

import os
import struct
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOURCE = os.path.join(ROOT, "assets", "logo.png")
PNG_SIZES = [16, 32, 48, 64, 128, 256, 512]
ICO_SIZES = [16, 32, 48, 64, 128, 256]


def decode_png(data):
    assert data[:8] == b"\x89PNG\r\n\x1a\n", "not a PNG"
    pos = 8
    idat = bytearray()
    width = height = bit_depth = color_type = None
    while pos < len(data):
        (length,) = struct.unpack(">I", data[pos : pos + 4])
        kind = data[pos + 4 : pos + 8]
        chunk = data[pos + 8 : pos + 8 + length]
        if kind == b"IHDR":
            width, height, bit_depth, color_type = struct.unpack(">IIBB", chunk[:10])
            interlace = chunk[12]
            assert interlace == 0, "interlaced PNG not supported by this script"
        elif kind == b"IDAT":
            idat.extend(chunk)
        elif kind == b"IEND":
            break
        pos += 12 + length
    assert bit_depth == 8 and color_type == 6, "expected RGBA8 PNG"
    raw = zlib.decompress(bytes(idat))
    stride = width * 4
    pixels = bytearray(width * height * 4)
    prev = bytearray(stride)
    offset = 0
    for y in range(height):
        filter_type = raw[offset]
        offset += 1
        line = bytearray(raw[offset : offset + stride])
        offset += stride
        if filter_type == 0:
            pass
        elif filter_type == 1:  # Sub
            for i in range(4, stride):
                line[i] = (line[i] + line[i - 4]) & 0xFF
        elif filter_type == 2:  # Up
            for i in range(stride):
                line[i] = (line[i] + prev[i]) & 0xFF
        elif filter_type == 3:  # Average
            for i in range(stride):
                left = line[i - 4] if i >= 4 else 0
                line[i] = (line[i] + (left + prev[i]) // 2) & 0xFF
        elif filter_type == 4:  # Paeth
            for i in range(stride):
                a = line[i - 4] if i >= 4 else 0
                b = prev[i]
                c = prev[i - 4] if i >= 4 else 0
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                predictor = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                line[i] = (line[i] + predictor) & 0xFF
        else:
            raise ValueError(f"unknown PNG filter {filter_type}")
        pixels[y * stride : (y + 1) * stride] = line
        prev = line
    return width, height, pixels


def encode_png(width, height, pixels):
    def chunk(kind, payload):
        crc = zlib.crc32(kind + payload) & 0xFFFFFFFF
        return struct.pack(">I", len(payload)) + kind + payload + struct.pack(">I", crc)

    stride = width * 4
    raw = bytearray()
    for y in range(height):
        raw.append(0)  # filter: None
        raw.extend(pixels[y * stride : (y + 1) * stride])
    ihdr = struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)
    return (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", ihdr)
        + chunk(b"IDAT", zlib.compress(bytes(raw), 9))
        + chunk(b"IEND", b"")
    )


def downscale(pixels, src_w, src_h, dst):
    """Area-average downscale of an RGBA8 buffer to dst x dst."""
    out = bytearray(dst * dst * 4)
    for dy in range(dst):
        y0 = dy * src_h // dst
        y1 = max(y0 + 1, (dy + 1) * src_h // dst)
        for dx in range(dst):
            x0 = dx * src_w // dst
            x1 = max(x0 + 1, (dx + 1) * src_w // dst)
            count = (x1 - x0) * (y1 - y0)
            sums = [0, 0, 0, 0]
            for y in range(y0, y1):
                row = y * src_w * 4
                for x in range(x0, x1):
                    i = row + x * 4
                    sums[0] += pixels[i]
                    sums[1] += pixels[i + 1]
                    sums[2] += pixels[i + 2]
                    sums[3] += pixels[i + 3]
            o = (dy * dst + dx) * 4
            for c in range(4):
                out[o + c] = sums[c] // count
    return out


def main():
    with open(SOURCE, "rb") as handle:
        width, height, pixels = decode_png(handle.read())
    alphas = pixels[3::4]
    print(
        f"source {width}x{height}, alpha min={min(alphas)} max={max(alphas)} "
        f"(opaque={min(alphas) == 255})"
    )
    assert width == height

    pngs = {}
    for size in PNG_SIZES:
        small = downscale(pixels, width, height, size)
        png = encode_png(size, size, small)
        pngs[size] = png
        directory = os.path.join(
            ROOT, "assets", "icons", "hicolor", f"{size}x{size}", "apps"
        )
        os.makedirs(directory, exist_ok=True)
        out_path = os.path.join(directory, "quintry.png")
        with open(out_path, "wb") as handle:
            handle.write(png)
        # Round-trip check.
        w2, h2, _ = decode_png(png)
        assert (w2, h2) == (size, size)
        print(f"wrote {out_path} ({len(png)} bytes)")

    # Windows .ico: header + PNG-compressed entries (Vista and later).
    header = struct.pack("<HHH", 0, 1, len(ICO_SIZES))
    offset = len(header) + 16 * len(ICO_SIZES)
    entries = bytearray()
    blobs = bytearray()
    for size in ICO_SIZES:
        png = pngs[size]
        dim = 0 if size == 256 else size
        entries += struct.pack(
            "<BBBBHHII", dim, dim, 0, 0, 1, 32, len(png), offset
        )
        blobs += png
        offset += len(png)
    ico_path = os.path.join(ROOT, "assets", "quintry.ico")
    with open(ico_path, "wb") as handle:
        handle.write(header + entries + blobs)
    print(f"wrote {ico_path} ({len(header) + len(entries) + len(blobs)} bytes)")


if __name__ == "__main__":
    main()
