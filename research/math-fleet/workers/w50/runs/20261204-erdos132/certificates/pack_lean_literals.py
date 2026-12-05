"""Losslessly pack Lean source containing large decimal bitmap literals.

Each long decimal becomes a length-prefixed little-endian magnitude before
XZ compression. Unpacking restores exact source bytes and checks every SHA-256.
The Lean checker always receives ordinary plain-text .lean files.
"""
import argparse
import hashlib
import io
from pathlib import Path, PurePosixPath
import re
import struct
import tarfile


DIGITS = re.compile(rb'[0-9]{32,}')


def pack_bytes(source):
    if b'\x00' in source:
        raise ValueError('NUL is reserved for the lossless integer escape')
    def integer(match):
        ascii_digits = match.group()
        if ascii_digits.startswith(b'0') or len(ascii_digits) > 4000:
            return ascii_digits
        n = int(ascii_digits)
        raw = n.to_bytes((n.bit_length()+7)//8, 'little')
        if len(raw) >= 65536:
            return ascii_digits
        return b'\x00' + struct.pack('<H', len(raw)) + raw
    return DIGITS.sub(integer, source)


def unpack_bytes(packed):
    out = bytearray()
    pos = 0
    while pos < len(packed):
        esc = packed.find(b'\x00', pos)
        if esc < 0:
            out.extend(packed[pos:])
            break
        out.extend(packed[pos:esc])
        if len(packed)-esc < 3:
            raise ValueError('truncated magnitude length')
        width, = struct.unpack_from('<H', packed, esc+1)
        pos = esc+3+width
        if not width or pos > len(packed):
            raise ValueError('invalid encoded magnitude')
        out.extend(str(int.from_bytes(packed[esc+3:pos], 'little')).encode())
    return bytes(out)


def put(archive, name, value):
    entry = tarfile.TarInfo(name)
    entry.size = len(value)
    entry.mtime = 0
    entry.mode = 0o644
    archive.addfile(entry, io.BytesIO(value))


def pack(source, target):
    manifest = []
    seen = set()
    with tarfile.open(source, 'r:xz') as raw, tarfile.open(target, 'w:xz', preset=4) as dest:
        for f in raw:
            p = PurePosixPath(f.name)
            if not f.isfile() or p.suffix != '.lean':
                continue
            if len(p.parts) != 2 or p.parts[0] != 'lean' or f.name in seen:
                raise ValueError('invalid Lean source member '+f.name)
            seen.add(f.name)
            original = raw.extractfile(f).read()
            encoded = pack_bytes(original)
            if unpack_bytes(encoded) != original:
                raise ValueError('local source round trip failed '+f.name)
            put(dest, f.name+'.dat', encoded)
            manifest.append((f.name, hashlib.sha256(original).hexdigest()))
        if not manifest:
            raise ValueError('empty source archive')
        original_manifest = raw.extractfile('source-sha256sums.txt').read()
        literal_manifest = ''.join(h+'  '+n+'\n' for n,h in sorted(manifest)).encode()
        if original_manifest != literal_manifest:
            raise ValueError('original source archive manifest disagrees with reconstructed hashes')
        put(dest, 'source-sha256sums.txt', literal_manifest)
    print(len(manifest), 'source modules;', source.stat().st_size, 'original archive bytes;',
          target.stat().st_size, 'packed archive bytes;', hashlib.sha256(target.read_bytes()).hexdigest())


def unpack(source, destination, verify_only=False):
    with tarfile.open(source, 'r:xz') as bundle:
        expected = {}
        for line in bundle.extractfile('source-sha256sums.txt').read().decode().splitlines():
            digest, name = line.split('  ', 1)
            p = PurePosixPath(name)
            if len(p.parts) != 2 or p.parts[0] != 'lean' or p.suffix != '.lean' or name in expected:
                raise ValueError('invalid source manifest entry '+name)
            expected[name] = digest
        checked = 0
        for member in bundle:
            if member.name == 'source-sha256sums.txt':
                continue
            if not member.isfile() or not member.name.endswith('.lean.dat'):
                raise ValueError('unexpected packed source member '+member.name)
            name = member.name[:-4]
            actual = unpack_bytes(bundle.extractfile(member).read())
            if hashlib.sha256(actual).hexdigest() != expected.pop(name, None):
                raise ValueError('restored source hash mismatch '+name)
            if not verify_only:
                target = destination / name
                target.parent.mkdir(exist_ok=True, parents=True)
                target.write_bytes(actual)
            checked += 1
        if expected or not checked:
            raise ValueError('incomplete source archive')
    print(checked, 'restored Lean sources verified')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='mode', required=True)
    for mode in ('pack','unpack','verify'):
        p = sub.add_parser(mode)
        p.add_argument('source', type=Path)
        if mode != 'verify':
            p.add_argument('output', type=Path)
    a = cli.parse_args()
    if a.mode == 'pack':
        pack(a.source, a.output)
    else:
        unpack(a.source, getattr(a,'output', None), a.mode == 'verify')
