"""Verify finite slab coverage, ledger integration, and discrete endpoint estimates."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import comb
from tempfile import TemporaryDirectory
from shutil import copyfile
from subprocess import run
import json
base=Path(__file__).resolve().parent
source=base/'finite_pressure_slab.py'; saved=base/'finite-pressure-slab-80-327-step1.json'
r=json.loads(saved.read_text())
def dig(p):return sha256(p.read_bytes()).hexdigest()
assert r['source_sha256']==dig(source)
rows=r['height_rows']
assert [x['h'] for x in rows]==list(range(80,328))
assert all(not x['missing'] and x['rows']==(64*x['h']+6)//7-(3*x['h']+1) for x in rows)
assert sum(x['rows'] for x in rows)==309876
assert min(x['least_loss'] for x in rows)>=12
for x in rows:assert sum(x['loss_histogram'].values())==x['rows']
def slab(k):return sum(Q(x['charge']) for x in rows if x['h']>=k)
assert slab(80)==Q(r['sum'])
tail=Q(json.loads((base.parent/'weighted-tail/transient-startup-receipt.json').read_text())['all_high_stage_sum'])
assert tail+slab(101)+Q(98,100)<1<tail+slab(100)+Q(98,100)
assert tail+slab(88)+Q(96892,100000)<1
# Verify original coverage on true low/high masks for several entire domains.
cases=0
for m in range(1,5):
    for w in range(max(2,3*m-1), min(3*m+3,13)):
        for c in range(1,4):
            s=w+c;B=1<<s;W=1<<w
            arcs=[0]*((m+1)*B+1)
            for x in range((m+1)*B):
                arcs[x+1]=arcs[x]+int(x//B+(x%B).bit_count()<=m)
            alpha=(w-m+1)//m;V=sum(comb(w,i) for i in range(m+1))
            M=arcs[-1]
            for ell in (max(1,w-3),w):
                D=1<<ell;R=W//D
                def val(x):
                    return arcs[min(len(arcs)-1,max(0,x+W))]-arcs[min(len(arcs)-1,max(0,x))]
                bins=[max(val(j),val(j+D)) for j in range(-W,len(arcs)-1,D)]
                assert sum(bins)<=2*R*M
                top=alpha*alpha
                assert sum(v*v for v in bins)*top**c*(top-1)<=2*R*V*V*(top+1)**c*top
                cases+=1
with TemporaryDirectory() as tmp:
    path=Path(tmp)
    copyfile(source,path/source.name)
    assert len(r['pressure_input_sha256'])==3
    for n,d in r['pressure_input_sha256'].items():
        original=base/n
        assert dig(original)==d
        assert json.loads(original.read_text())['source_sha256']=='00084cc5cab7556bf56566fe8255bae80bacc785f29fb10a2fed96f6d5fae144'
        (path/n).symlink_to(original)
    run(['python3',str(path/source.name),'80','327'],check=True,stdout=open('/dev/null','w'))
    replay=json.loads((path/saved.name).read_bytes())
    for section in r:
        assert replay[section]==r[section],section
    assert replay==r
    replay['pressure_input_sha256']={k:replay['pressure_input_sha256'][k] for k in r['pressure_input_sha256']}
    assert (json.dumps(replay,indent=2)+'\n').encode()==saved.read_bytes()
print('actual moment configurations',cases,'exact slab stages',sum(x['rows'] for x in rows),'h101 cumulative',float(tail+slab(101)))
