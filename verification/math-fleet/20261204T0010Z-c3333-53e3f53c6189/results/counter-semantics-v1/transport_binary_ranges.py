#!/usr/bin/env python3
"""Stage large Git blob chunks as verified byte-range recipes.

The result builder still generates the original Base64 string in memory. We
retain its length and SHA-256 instead of a second on-disk copy. The renderer
regenerates the exact string from the frozen payload and checks both values.
All checked files and receipts retain their original bytes.
"""
import base64
import hashlib
import json
import re
import runpy
import sys
import zlib
from pathlib import Path
from unittest.mock import patch

PREFIX = 'verified-binary-range-v1:'
PATTERN = re.compile(r'^([0-9a-f]{40})-([0-9]{3})\.base64$')
WIDTH = 500_000


def stage(builder, args):
    name = Path(builder).name
    assert Path(builder).resolve().parent == Path(__file__).resolve().parent
    assert re.fullmatch('prepare_[a-z0-9_]*completed_results.py', name)
    real_write = Path.write_text
    real_bytes = Path.write_bytes
    def write(path, data, *a, **kw):
        if re.fullmatch(r'tree-text-[0-9]{3}\.jsonpart', path.name):
            assert path.parent.name.startswith('result-transport-')
            raw = data.encode('utf-8')
            packed = zlib.compress(raw)
            assert zlib.decompress(packed) == raw
            real_bytes(path, b'verified-tree-zlib-v1\n'+packed)
            return len(data)
        m = PATTERN.fullmatch(path.name)
        if not m:
            return real_write(path, data, *a, **kw)
        assert path.parent.name.startswith('result-transport-') and 0 < len(data) <= WIDTH
        assert len(data)%4 == 0 and re.fullmatch(r'[A-Za-z0-9+/]*={0,2}', data)
        # The builder splits on a boundary divisible by four, hence each
        # chunk re-encodes independently from an integral number of bytes.
        offset = int(m[2])*WIDTH//4*3
        size = len(data)//4*3 - (len(data)-len(data.rstrip('=')))
        recipe = {'git_blob':m[1], 'offset':offset, 'bytes':size, 'chars':len(data),
                  'encoded_sha256':hashlib.sha256(data.encode('ascii')).hexdigest()}
        real_write(path, PREFIX + json.dumps(recipe, separators=(',',':')) + '\n')
        return len(data)
    def payload_bytes(path, data):
        parts = path.parts
        if 'results' in parts:
            i = parts.index('results')
            if len(parts) > i+2 and parts[i+2] == 'bridge-observations':
                assert any(p.startswith('result-update-') for p in parts[:i])
                source = Path(__file__).resolve().parent.joinpath(*parts[i+2:])
                assert source.is_file() and not source.is_symlink() and source.read_bytes() == data
                path.hardlink_to(source)
                return len(data)
        return real_bytes(path, data)
    sys.argv = [builder, *args]
    with patch.object(Path, 'write_text', write), patch.object(Path, 'write_bytes', payload_bytes):
        runpy.run_path(builder, run_name='__main__')


def render(path):
    path = Path(path)
    assert path.is_file() and not path.is_symlink()
    content = path.read_bytes()
    magic = b'verified-tree-zlib-v1\n'
    if content.startswith(magic):
        sys.stdout.buffer.write(zlib.decompress(content[len(magic):]))
        return
    marker = content.decode('utf-8')
    if not marker.startswith(PREFIX):
        sys.stdout.write(marker)
        return
    match = PATTERN.fullmatch(path.name)
    r = json.loads(marker[len(PREFIX):])
    assert match and match[1] == r['git_blob'] and r['offset'] == int(match[2])*WIDTH//4*3
    tr = path.parent
    assert tr.name.startswith('result-transport-')
    data_dir = tr.parent / tr.name.replace('result-transport-', 'result-update-', 1)
    index = json.loads((tr/'index.json').read_bytes())
    found = [b for b in index['blobs'] if b['git_blob'] == r['git_blob'] and path.name in b['chunks']]
    assert found and len({b['sha256'] for b in found}) == 1
    rel = Path(found[0]['path']); assert not rel.is_absolute() and '..' not in rel.parts
    source = data_dir / rel
    assert not source.is_symlink() and source.stat().st_size == found[0]['bytes']
    with source.open('rb') as f:
        f.seek(r['offset'])
        chunk = f.read(r['bytes'])
    encoded = base64.b64encode(chunk)
    assert len(chunk) == r['bytes'] and len(encoded) == r['chars']
    assert hashlib.sha256(encoded).hexdigest() == r['encoded_sha256']
    sys.stdout.buffer.write(encoded)


if __name__ == '__main__':
    if sys.argv[1] == 'stage':
        stage(sys.argv[2], sys.argv[3:])
    else:
        assert sys.argv[1] == 'render' and len(sys.argv) == 3
        render(sys.argv[2])
