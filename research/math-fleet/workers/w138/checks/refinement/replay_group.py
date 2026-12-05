from pathlib import Path
import sys,os,json,hashlib
root=Path(__file__).resolve().parent.parent
data=root/'w138-split'
os.chdir(root/'w138-resumed')
local=Path('verification/w138-e107-solver').resolve()
sys.path.insert(0,str(local))
from pooled import compact
from portable_pool import generate
from solve import TARGET
group=int(sys.argv[1])
out=data/'refined'/('g'+str(group))
trace=data/'recore/e7ccd4da71-76/verified.lrat.gz'
explicit=data/'refined/deep/Explicit.lean'
pool=out/f'Pooled{group}.lean'
compact(trace,explicit,local/'Pooled.lean.in',pool,group,True)
tmp=out/'template.lean'
generate(pool,trace,tmp,4)
s=tmp.read_text()
assert s.count('/- Finite sixteen-point certificate')==s.count('simp_all <;> omega')==1
s=s.replace('/- Finite sixteen-point certificate','/-! Finite sixteen-point certificate').replace('simp_all <;> omega','simp_all')
can=out/'canonical'
(can/'proofs').mkdir(exist_ok=True,parents=True)
for name in ('tools','data','reductions'):
    p=can/name
    if not p.exists():p.symlink_to((root/'w138-local-check/canonical'/name).resolve(),target_is_directory=True)
(can/'proofs'/(TARGET+'.lean')).write_text(s)
assert (out/f'Pooled{group}.json').is_file() and json.loads((out/f'Pooled{group}.json').read_text())['fully_replayed']
print('Exact source',len(s.encode()),hashlib.sha256(s.encode()).hexdigest(),flush=True)
