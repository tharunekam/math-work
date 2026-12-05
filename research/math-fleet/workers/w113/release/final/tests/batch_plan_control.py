import json, hashlib
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from batch_plan import make_plan, prerequisite
here=Path(__file__).resolve().parent
root="Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1"
files=json.loads((here/"registered-paths.json").read_text())
assert len(files)==262
base=prerequisite("proofs/"+root+".lean")
def check(data,preexisting,limit=200):
    batches=make_plan(data,preexisting,root,limit)
    known={base,*preexisting}
    owners={}
    for b in batches:
        s=set(b['paths'])
        assert 0<len(s)==len(b['paths'])<=limit and not s&known
        reductions={t for t in s if t.startswith('reductions/')}
        proofs=s-reductions
        assert all(prerequisite(t) in known for t in reductions)
        assert all(prerequisite(t) in known|reductions for t in proofs)
        req={prerequisite(t) for t in s}-s
        assert set(b['requires_paths'])==req and set(b['after'])=={owners[p] for p in req if p in owners}
        known.update(s);owners.update(dict.fromkeys(s,b['id']))
    assert known==set(data)|{base}
    return [len(b['paths']) for b in batches]
actual=check(files,[])
one=make_plan(files,[],root)[0]
assert len(check(files,one['paths']))>0
assert check(files,list(files))==[]
assert not make_plan({},[],root)
assert sum(check(files,[],1))==262
# Exercise the upstream's exact cap with a wider complete four-child reduction tree.
wide={}
def add(node,depth):
    if depth==0:
        name='proofs/'+node+'.lean'
    else:
        name='reductions/'+node+'.R1.lean'
        for k in range(1,5):add(node+f'.R1.H{k}',depth-1)
    wide[name]=hashlib.sha256(name.encode()).hexdigest()
add(root,5)
sizes=check(wide,[])
assert len(wide)==1365 and 200 in sizes
orphan=dict(files); orphan.pop('reductions/'+root+'.R1.lean')
try: make_plan(orphan,[],root)
except ValueError: pass
else: raise AssertionError('accepted missing reduction')
print(json.dumps({'registered_targets':len(files),'registered_partition':actual,'large_control_targets':len(wide),
'large_control_partition':sizes,'cap':200,'single_file_cap_rechecked':len(files),'missing_parent_rejected':True},indent=2))
