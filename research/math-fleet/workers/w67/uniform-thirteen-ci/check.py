"""Run independent exact native algorithms and retain the checker streams."""
import collections
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import time

root = Path(sys.argv[1]).resolve()
thirteen = root / 'uniform-thirteen'
result = Path('result').resolve()
result.mkdir(exist_ok=True)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def run(label, command, data=None):
    tick = time.monotonic()
    out = subprocess.run(command, input=data, capture_output=True, timeout=5400)
    (result / (label + '.stdout')).write_bytes(out.stdout)
    (result / (label + '.stderr')).write_bytes(out.stderr)
    (result / (label + '.json')).write_text(json.dumps({
        'command': list(map(str, command)), 'exit': out.returncode,
        'stdout_sha256': sha(out.stdout), 'stderr_sha256': sha(out.stderr),
        'input_sha256': sha(data) if data is not None else None,
        'elapsed_seconds': round(time.monotonic() - tick, 3)}, indent=2) + '\n')
    out.check_returncode()
    return out.stdout

js = json.loads(run('opposing-pairs', ['node', str(thirteen / 'check.mjs')]))
assert js['maximum'] == '1212/2197' and js['witness']['ordered'] == 1212
assert js['witness']['quadruples'] == 28561
cpp = root / 'uniform-twelve' / 'maximum_directions.cpp'
exe = result / 'row-search'
run('compile', ['g++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror', str(cpp), '-o', str(exe)])
with tarfile.open(thirteen / 'ordinary173-source.tar') as archive:
    raw = gzip.decompress(archive.extractfile('verified13.masks.gz').read())
assert sha(raw) == '1f02276acd28521b396c01ef25d4b48f2d1b4ca859b5078ae961e2faf4c2e2c7'
size173 = [format(int.from_bytes(raw[k:k+36], 'little'), '0286b')[::-1] for k in range(0, len(raw), 36)]
group12 = json.loads(gzip.decompress((root / 'fourteen' / 'order12.json.gz').read_bytes()))
size174 = (thirteen / 'ordinary174.txt').read_text().splitlines()
cases = [(group12['s12e134'], 12, 319, 134, 4881), (size173, 13, 405, 173, 13577), (size174, 13, 405, 174, 138)]
summaries = []
for index, (words, n, score, edges, count) in enumerate(cases):
    assert len(words) == count and all(w.count('1') == edges for w in words)
    data = ('\n'.join(words) + '\n').encode()
    assert js['batches'][index]['input_sha256'] == sha(data)
    stdout = run('rows-' + str(edges), [str(exe), str(n), str(score)], data)
    rows = [list(map(int, line.split())) for line in stdout.splitlines()]
    assert len(rows) == count
    assert all(row[0:3] == [i, edges, -1] and len(row) == 4 and row[3] > 0 for i, row in enumerate(rows))
    summaries.append({'n': n, 'edges': edges, 'minimum_score': score, 'families': count,
                      'search_nodes': sum(row[3] for row in rows), 'exceedances': 0})
exe.unlink()
receipt = {'worker_commit': os.environ['GITHUB_SHA'], 'run': os.environ['GITHUB_RUN_ID'],
           'compiler': subprocess.check_output(['g++','--version'], text=True).splitlines()[0],
           'node': js['node'], 'source_cpp_sha256': sha(cpp.read_bytes()),
           'source_js_sha256': js['source_sha256'], 'native_rows': summaries,
           'attainment': js['witness'], 'exact_uniform_density': js['maximum']}
(result / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
