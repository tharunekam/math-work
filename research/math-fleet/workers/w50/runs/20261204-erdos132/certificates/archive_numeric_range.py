"""Rebuild each in-scope Lean module and compare it with the raw hosted kernel transcript.

The JSON input maps exact source basenames to SHA-256 from the successful job.
All generated modules in the numerical order for every root must be present.
The output tar contains the exact checked Lean source, without compiled objects.
"""
import argparse
from functools import partial
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

from emit_bulk_projected import group_pages, render
from pack_lean_literals import pack_bytes, unpack_bytes
from projected_domains import Domains


def write_member(archive, name, contents):
    info = tarfile.TarInfo(name)
    info.size = len(contents)
    info.mode = 0o644
    info.mtime = 0
    archive.addfile(info, io.BytesIO(contents))


def compare_root(root, rows, *, data, homes, source, seen, expected, archive, scratch, packed):
    with TemporaryDirectory(dir=scratch) as tmp:
        work = Path(tmp)
        raw = work/'raw'
        result = work/'numeric'
        raw.mkdir()
        render(data, root, rows, raw, homes)
        subprocess.run([sys.executable, str(source/'conditional_root.py'), str(root), str(raw),
                        str(result), '--shared-pages'], check=True, stdout=subprocess.DEVNULL)
        order = (result/f'ProjectionR{root}.order').read_text().splitlines()
        for name in order:
            filename = name+'.lean'
            contents = (result/filename).read_bytes()
            digest = hashlib.sha256(contents).hexdigest()
            if filename in seen or expected.get(filename) != digest:
                raise ValueError(('duplicate or mismatched source', filename, digest, expected.get(filename)))
            seen.add(filename)
            if packed:
                encoded = pack_bytes(contents)
                if unpack_bytes(encoded) != contents:
                    raise ValueError('failed numeric literal round trip: '+filename)
                write_member(archive, 'lean/'+filename+'.dat', encoded)
            else:
                write_member(archive, 'lean/'+filename, contents)
    if len(seen) % 100 < len(order):
        print('matched through root', root, ':', len(seen), 'exact sources', flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('cover', type=Path)
    args.add_argument('manifest', type=Path)
    args.add_argument('output', type=Path)
    args.add_argument('--first', type=int, required=True)
    args.add_argument('--last', type=int, required=True)
    args.add_argument('--scratch', type=Path)
    args.add_argument('--packed', action='store_true', help='write a smaller lossless literal archive')
    a = args.parse_args()
    root = Path(__file__).resolve().parent
    record = json.loads(a.manifest.read_text())
    expected = record.get('source_sha256', record)
    if not expected or any(not n.endswith('.lean') or len(h)!=64 for n,h in expected.items()):
        raise ValueError('invalid exact numeric source manifest')
    seen = set()
    data = Domains(root)
    homes = group_pages(data.groups)
    temp = a.output.with_suffix(a.output.suffix+'.partial')
    with tarfile.open(temp, 'w:xz', preset=4 if a.packed else 3) as archive:
        visit = partial(compare_root, data=data, homes=homes, source=root, seen=seen, expected=expected,
                        archive=archive, scratch=a.scratch, packed=a.packed)
        data.run(a.cover, visit, a.first, a.last)
        if seen != set(expected):
            raise ValueError(('the range has missing sources', sorted(set(expected)-seen)))
        write_member(archive, 'source-sha256sums.txt',
                     ''.join(expected[n]+'  lean/'+n+'\n' for n in sorted(expected)).encode())
    temp.replace(a.output)
    print(len(seen), 'byte-identical Lean sources;', hashlib.sha256(a.output.read_bytes()).hexdigest(),
          a.output.name, a.output.stat().st_size, 'bytes', flush=True)


if __name__ == '__main__':
    main()
