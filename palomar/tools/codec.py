"""LZ4 block format with a checked little-endian size. Only used by offline tools."""
import ctypes as c
import struct

lib = c.CDLL("liblz4.so.1")
limit = 64*1024**2


def encode_block(raw):
    size = len(raw)
    if not 0 < size <= limit:
        raise ValueError('invalid dictionary length')
    dst = c.create_string_buffer(lib.LZ4_compressBound(size))
    n = lib.LZ4_compress_HC(raw, dst, size, len(dst), 9)
    if n <= 0:
        raise ValueError('LZ4 compression failed')
    return struct.pack('<I', size)+dst[:n]


def decode_block(block):
    size, = struct.unpack_from('<I',block)
    if not 0 < size <= limit or not 4 < len(block) <= limit*2:
        raise ValueError('invalid size')
    dst = c.create_string_buffer(size)
    if lib.LZ4_decompress_safe(block[4:],dst,len(block)-4,size) != size:
        raise ValueError('bad dictionary block')
    return dst.raw
