"""Check the exact 22-class cover and replay requested complete finite roots."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

p=argparse.ArgumentParser()
p.add_argument('--full',action='store_true',help='re-execute all 517 complete tree searches')
p.add_argument('--case',type=int,action='append',help='re-execute all root searches for a particular core')
p.add_argument('--generators',action='store_true',help='compare both physical quad generators on every pivot')
a=p.parse_args()
def run(args):return subprocess.run([str(x) for x in args],check=True,capture_output=True,text=True).stdout
source=json.load(open('complete-517-orbits.json'))
payload=zlib.decompress(base64.b64decode(source['zlib_base64']))
assert hashlib.sha256(payload).hexdigest()==source['raw_sha256']
contents=json.loads(payload);rows=contents['cases']
assert contents['status']=='complete' and list(range(22))==contents['complete_physical_core_ids']
print(run([sys.executable,'verify-core-pivots.py']).strip())
O=json.load(open('pivot-orbits.json'))
expected={(i,tuple(orbit)) for i,g in enumerate(O) for orbit in g['orbits']}
seen={(r['case'],tuple(r['transported_pivots'])) for r in rows}
assert len(rows)==len(seen)==517 and seen==expected
assert all(r['pivot'] in r['transported_pivots'] and r['initial_options']>0 and 0<r['leaf_nodes']<=r['nodes'] for r in rows)
assert (sum(len(r['transported_pivots']) for r in rows),sum(r['initial_options'] for r in rows),sum(r['nodes'] for r in rows),sum(r['leaf_nodes'] for r in rows))==(752,14967,10982090,6675734)
with tempfile.TemporaryDirectory() as td:
 tmp=Path(td);built={}
 def compile_source(name):
    if name not in built:
        run(['c++','-std=c++17','-O2','-march=native',name+'.cpp','-o',tmp/name]);built[name]=tmp/name
    return built[name]
 if a.generators:
    f=tmp/'all-quads.tsv';run([compile_source('compare-physical-quads'),'all22.tsv',f,0,21,-1,0])
    assert hashlib.sha256(f.read_bytes()).hexdigest()=='c65bdf10015e395b76eec88e1b43432ff6d27bfe156816894f908e1574cea8c5'
    print('All 14,132,901 single-maximum quadrangles agree across both generators')
 for r in rows:
    if not a.full and r['case'] not in (a.case or []):continue
    f=tmp/'root.tsv';run([compile_source(r['engine']),'all22.tsv',f,r['case'],r['case'],r['pivot'],2000000])
    x=f.read_text().split()
    reference=[r['case'],r['pivot'],r['candidate_quads'],r['first_maximum'],r['first_mate'],r['initial_options'],r['initial_options'],r['nodes'],r['leaf_nodes']]
    assert x[-1]=='excluded' and list(map(int,x[:-1]))==reference,(r,x)
    print('replayed',r['case'],r['pivot'],r['nodes'],flush=True)
print('Complete 22-core cover: 752 physical pivots, 517 finite searches, 14,967 root alternatives, 10,982,090 nodes')
