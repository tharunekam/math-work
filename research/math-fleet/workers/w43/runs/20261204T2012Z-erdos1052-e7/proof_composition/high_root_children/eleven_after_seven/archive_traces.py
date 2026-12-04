"""Pack or restore the four closed numeric branches, checking all source chunks."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('action', choices=['pack', 'restore'])
options = parser.parse_args()
root = Path(__file__).resolve().parent
archive = root / 'closed_traces.jsonl.gz.b64'
primes = [17, 19, 29, 31]
sha = lambda b: hashlib.sha256(b).hexdigest()
if options.action == 'pack':
    records = []
    for prime in primes:
        sub = root / f'child_{prime}'
        state = json.loads((sub / 'checkpoint.json').read_text())
        if state['status'] != 'COMPLETE_UNVERIFIED' or state['frames']:
            raise RuntimeError(f'Incomplete branch {prime}')
        for segment in state['sealed_chunks']:
            data = (sub / 'chunks' / segment['file']).read_bytes()
            if sha(data) != segment['sha256']:
                raise RuntimeError('A source chunk failed its recorded checksum')
            # Keep the exact original JSONL content, including its final newline.
            records.append({'prime':prime, 'file':segment['file'], 'sha256':sha(data),'content':data.decode()})
    content = ''.join(json.dumps(r, separators=(',',':'))+'\n' for r in records).encode()
    archive.write_bytes(base64.encodebytes(gzip.compress(content, compresslevel=9, mtime=0)))
else:
    records = list(map(json.loads,gzip.decompress(base64.b64decode(archive.read_bytes())).splitlines()))
    by_key = {(r['prime'], r['file']):r for r in records}
    expected = {}
    for prime in primes:
        sub = root / f'child_{prime}'
        for segment in json.loads((sub/'checkpoint.json').read_text())['sealed_chunks']:
            expected[(prime,segment['file'])] = segment
    if set(expected) != set(by_key) or len(records) != len(by_key):
        raise RuntimeError('Archived chunks differ from the four sealed manifests')
    for (prime,name),segment in expected.items():
        if not name.startswith('sealed') or len(name) != len('sealed00000.jsonl') or not name[6:11].isdigit() or not name.endswith('.jsonl'):
            raise ValueError(f'Invalid sealed chunk filename: {name}')
        row = by_key[(prime,name)]
        value = row['content'].encode()
        if sha(value) != row['sha256'] or sha(value) != segment['sha256'] or len(value) != segment['bytes'] or len(value.splitlines()) != segment['node_count']:
            raise ValueError('Archive failed a checkpoint digest, size, or node count')
        dest = root / f'child_{prime}' / 'chunks' / name
        if dest.exists() and dest.read_bytes() != value:
            raise FileExistsError(dest)
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(value)
print(sha(archive.read_bytes()),archive.stat().st_size)
