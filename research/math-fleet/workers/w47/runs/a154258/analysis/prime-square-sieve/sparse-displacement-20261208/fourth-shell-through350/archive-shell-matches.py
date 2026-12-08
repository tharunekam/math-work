"""Pack an exact witness table by columns; verify the original ASCII stream on reconstruction."""
import argparse, base64, gzip, hashlib, io, json, struct
from array import array
from pathlib import Path

def digest(data):
    return hashlib.sha256(data).hexdigest()

def unpack(data):
    raw = gzip.decompress(data)
    count = struct.unpack_from('<I', raw)[0]
    assert len(raw) == 4 + count * 14
    columns = []
    start = 4
    for code in ('I', 'H', 'H', 'H', 'H', 'H'):
        width = struct.calcsize('<' + code)
        col = [n[0] for n in struct.iter_unpack('<' + code, raw[start:start + count*width])]
        columns.append(col)
        start += count*width
    src = 0
    for row in zip(*columns):
        src += row[0]
        yield (' '.join(map(str, (src,) + row[1:])) + '\n').encode()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    args.archive.mkdir(exist_ok=True)
    columns = [array(t) for t in 'IHHHHH']
    previous = 0
    with args.source.open() as f:
        for line in f:
            src, i, j, k, s, t = map(int, line.split())
            for col, val in zip(columns, (src - previous, i, j, k, s, t)):
                col.append(val)
            previous = src
    n = len(columns[0])
    size = struct.pack('<I', n)
    import sys
    if sys.byteorder != 'little':
        for col in columns: col.byteswap()
    assert [col.itemsize for col in columns] == [4, 2, 2, 2, 2, 2]
    packed = gzip.compress(size + b''.join(col.tobytes() for col in columns), mtime=0)
    chunks = []
    for k in range(0, len(packed), 48000):
        name = f'matches-{k//48000:03d}.b64'
        part = packed[k:k+48000]
        (args.archive/name).write_bytes(base64.b64encode(part) + b'\n')
        chunks.append([name, len(part), digest(part)])
    roundtrip = hashlib.sha256()
    for record in unpack(b''.join(base64.b64decode((args.archive/e[0]).read_bytes()) for e in chunks)):
        roundtrip.update(record)
    assert roundtrip.hexdigest() == digest(args.source.read_bytes())
    meta = dict(entries=n, packed_bytes=len(packed), packed_sha256=digest(packed),
                original_tsv_sha256=roundtrip.hexdigest(), chunks=chunks, replay_exit=0)
    (args.archive/'manifest.json').write_text(json.dumps(meta, indent=2) + '\n')
    print(n, len(packed), len(chunks), roundtrip.hexdigest(), flush=True)

if __name__ == '__main__': main()
