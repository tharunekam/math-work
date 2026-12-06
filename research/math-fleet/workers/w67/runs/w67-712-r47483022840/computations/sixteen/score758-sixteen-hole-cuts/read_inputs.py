import gzip,hashlib,tarfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def inputs():
    with tarfile.open(ROOT/'173.tar') as archive:
        raw = gzip.decompress(archive.extractfile('verified13.masks.gz').read())
    assert hashlib.sha256(raw).hexdigest() == '1f02276acd28521b396c01ef25d4b48f2d1b4ca859b5078ae961e2faf4c2e2c7'
    small = []
    for offset in range(0,len(raw),36):
        bits = int.from_bytes(raw[offset:offset+36], 'little')
        assert bits.bit_count() == 173
        small.append(format(bits, '0286b')[::-1])
    large = (ROOT/'ordinary174.txt').read_text().splitlines()
    assert len(small)==13577 and len(large)==138
    return small+large

