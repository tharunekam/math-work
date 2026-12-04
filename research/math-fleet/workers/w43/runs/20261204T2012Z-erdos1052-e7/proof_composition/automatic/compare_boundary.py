"""Compare deterministic boundary search with the frozen 100000-node v9 prefix.
Record changed branching as well as arithmetic guard acceptance. This runs
the numerical Global model. It does not invoke the separate Lean Strong pilot.
"""
import collections
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import time

directory = Path(__file__).resolve().parent
run = directory.parents[1]
sys.path.insert(0,str(run/'search_acceleration'))
from candidate_window_v9 import WindowModel

def sha(data):
    return hashlib.sha256(data).hexdigest()

generator = run/'generator'
manifest = json.loads((generator/'v9_100000.manifest.json').read_text())
archive = generator/'v9_high_100000.tar.gz'
archive_hash = sha(archive.read_bytes())
assert archive_hash == next(row['sha256'] for row in manifest['durable_files']
                            if row['path'] == 'generator/' + archive.name)
rows = {}
with tarfile.open(archive, 'r:gz') as stream:
    for entry in stream:
        if entry.name.endswith('/checkpoint.json'):
            checkpoint = json.load(stream.extractfile(entry))
        elif '/chunks/sealed' in entry.name:
            for line in stream.extractfile(entry):
                row = json.loads(line)
                assert row['id'] not in rows
                rows[row['id']] = row
assert len(rows) == checkpoint['closed_nodes'] == 99977
pending = {f['id']:f for f in checkpoint['frames']}
model = WindowModel('high',(generator/'SevenArith.snapshot.lean').read_text(),2**21,
                    7,16,8,True,True,mersenne_odd_tail=True,mersenne_window=True,
                    reserved_none=True,residue_modulus=1155)
counts = collections.Counter()
examples = collections.defaultdict(list)
checks = 0
output = hashlib.sha256()
start = time.monotonic()
for index,row in sorted(rows.items()):
    path = []
    node = row
    while node['parent'] is not None:
        path.append(node['incoming_prime'])
        parent = node['parent']
        node = rows[parent] if parent in rows else pending[parent]
    X = path + [23,137,547]
    N = row['N']
    params = model.params(X)
    U,V = model.cutoff(X,params,N)
    existing = [p for p,_ in row['children']]
    assert (U,V,model.live_children(N,U)) == (row['U'],row['V'],existing)
    low = max(5,N)
    H = model.window_bounds[1] // 16
    before = model.tested
    if model.sharp(X,params,low,16*low):
        alternative = low
    else:
        alternative = H
        for p in model.live_children(low,H):
            if model.sharp(X,params,p,16*p):
                alternative = p
                break
            if model.sharp(X,params,p+1,16*(p+1)):
                alternative = p+1
                break
    accepted = model.sharp(X,params,alternative,16*alternative)
    checks += model.tested-before-1
    new = model.live_children(N,alternative)
    comparison = ('rejected' if not accepted else 'unchanged_children' if new == existing
                  else 'fewer_children' if len(new)<len(existing) else 'more_children')
    assert new[:len(existing)] == existing or existing[:len(new)] == new
    counts[comparison] += 1
    counts['same_cutoff'] += int(U==alternative)
    counts['extra_children'] += max(0,len(new)-len(existing))
    counts['removed_children'] += max(0,len(existing)-len(new))
    if comparison != 'unchanged_children' and len(examples[comparison])<5:
        examples[comparison].append({'id':index,'old':U,'new':alternative,'old_children':existing,'new_children':new})
    output.update((json.dumps([index,alternative,accepted,new],separators=(',',':'))+'\n').encode())
result = {'scope':'Numerical comparison at all archived closed states; the frontier and the target stay open.',
          'archive_sha256':archive_hash,'source_sha256':sha(Path(__file__).read_bytes()),
          'indexed_source_sha256':sha((run/'search_acceleration/candidate_window_v9.py').read_bytes()),
          'visited':len(rows),'counts':dict(counts),'examples':dict(examples),
          'selection_guard_evaluations':checks,'elapsed_seconds':time.monotonic()-start,
          'output_sha256':output.hexdigest()}
(directory/'boundary_comparison.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('examples',)},indent=2))
