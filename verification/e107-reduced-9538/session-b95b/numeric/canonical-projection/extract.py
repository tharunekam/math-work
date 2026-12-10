"""Recover the verbatim computational projection from its immutable source."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--source', type=Path, help='Optional local copy of the exact original source')
args = parser.parse_args()
m = json.loads((HERE / 'manifest.json').read_text())
data = (args.source.read_bytes() if args.source else subprocess.check_output([
    'git', '-C', str(HERE.parents[4]), 'show', m['source_commit'] + ':' + m['source_path']]))
assert len(data) == m['source_bytes']
assert hashlib.sha256(data).hexdigest() == m['source_sha256']
assert hashlib.sha1(b'blob ' + str(len(data)).encode() + bytes([0]) + data).hexdigest() == m['source_git_blob']
lines = data.decode().splitlines(keepends=True)
text = (HERE / 'canonical-frame.txt').read_text()
for i, span in enumerate(m['verbatim_spans']):
    part = ''.join(lines[span['first_line'] - 1:span['last_line']])
    assert hashlib.sha256(part.encode()).hexdigest() == span['sha256']
    marker = '@@span:' + str(i) + '@@' + chr(10)
    assert text.count(marker) == 1
    text = text.replace(marker, part)
assert len(text.encode()) == m['extracted_bytes']
assert hashlib.sha256(text.encode()).hexdigest() == m['extracted_sha256']
(HERE / 'CanonicalNumeric.lean').write_text(text)
print(m['extracted_sha256'])
