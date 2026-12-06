"""Produce source-bound positive LRAT for a disjoint collection of genuine first-red pairs."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

code, solver, shard, output = Path(__file__).resolve().parent, Path(sys.argv[1]).resolve(), int(sys.argv[2]), Path(sys.argv[3]).resolve()
output.mkdir(parents=True, exist_ok=True)
manifest_bytes = (code / 'front-pairs-125.json').read_bytes()
selection = json.loads((code / 'front-pairs-native-selection.json').read_text())
assert hashlib.sha256(manifest_bytes).hexdigest() == selection['manifest_sha256']
manifest = json.loads(manifest_bytes)
parents = [r for r in manifest['pairs'] if r['shard'] == shard]
assert 3 <= len(parents) <= 5

def dump(where, data):
    where.write_text(json.dumps(data, indent=2) + '\n')

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for data in iter(lambda: stream.read(1 << 20), b''):
            h.update(data)
    return h.hexdigest()

def run(prefix, root=None):
    label = '-'.join(map(str, prefix))
    work = output / ('work-' + label)
    target = output / label
    work.mkdir()
    target.mkdir()
    subprocess.run(['node', str(code / 'native-input.cjs'), label, str(work)], check=True)
    source = json.loads((work / 'input.json').read_text())
    shutil.copy(work / 'input.json', target)
    if root:
        assert (source['rows'],source['profiles'],source['sha256']) == (root['rows'],root['profiles'],root['source_sha256'])
    assert source['sha256'] == digest(work/'input.cnf')
    budget = 600 if len(prefix) == 2 else 240
    start = time.monotonic()
    with (target / 'solver.log').open('w') as log:
        outcome = subprocess.run([str(solver),'--plain','--lrat','--no-binary','-c','1000000','-t',str(budget),'input.cnf','solver.lrat'],cwd=work,stdout=log,stderr=subprocess.STDOUT).returncode
    record = {'known':prefix,'source':source,'exit':outcome,'elapsed_seconds':round(time.monotonic()-start,3)}
    dump(target / 'result.json', record)
    if outcome == 20:
        subprocess.run(['node','--max-old-space-size=5500',str(code/'strict-lrat.cjs'),'input.cnf','solver.lrat','.'],cwd=work,check=True)
        strict=json.loads((work/'strict-receipt.json').read_text())
        assert strict['inputSHA256']==source['sha256']
        shutil.copy(work/'strict-receipt.json',target)
        with (target/'strict.lrat.xz').open('wb') as dst:
            subprocess.run(['xz','-1','-T2','-c',str(work/'strict.lrat')],stdout=dst,check=True)
        record['strict']=strict
        record['archive_sha256']=digest(target/'strict.lrat.xz')
        record['archive_bytes']=(target/'strict.lrat.xz').stat().st_size
        dump(target/'result.json',record)
        shutil.rmtree(work)
        print('VERIFIED', label, strict['retained'], strict['retainedHints'],flush=True)
        return True
    if outcome!=0:
        raise RuntimeError(f'{label} had unexpected solver exit {outcome}; inspect solver.log')
    shutil.rmtree(work)
    print('BUDGET',label,flush=True)
    if len(prefix)>2:
        return False
    children=[prefix+[j] for j in range(prefix[-1]+1,prefix[-1]+18)]
    closed=[run(child) for child in children]
    record['covers_by_next_red']=children
    record['all_children_closed']=all(closed)
    dump(target/'result.json',record)
    return all(closed)

summary=[]
for r in parents:
    pre=[r['first'],r['second']]
    answer=run(pre,r)
    summary.append({'known':pre,'verified':answer})
    dump(output/'shard.json',{'shard':shard,'results':summary})
if not all(item['verified'] for item in summary):
    sys.exit(2)
