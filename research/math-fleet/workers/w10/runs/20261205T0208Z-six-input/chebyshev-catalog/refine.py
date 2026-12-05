"""Lift only the surviving exponent residues; full-period constraints then project to each new modulus."""
from pathlib import Path
from sympy import primerange
import json
import period
here=Path(__file__).resolve().parent
prev=json.loads((here/'period.json').read_text())
catalog=json.loads((here/'results.json').read_text())['rows']
rows=[]
for row in prev:
    if row['all_degrees_excluded']:continue
    a,b,c=row['abc'];x=row['anchor']
    zz=int(next(z['z'] for z in catalog if z['abc']==row['abc'] and z['anchor']==x))
    period.bound=row['period']
    mask=list(range(period.bound))
    for s in row['steps']:
        _,d,good=period.constraint(a,b,c,zz,s['p'],s['k'])
        mask=[k for k in mask if k%d in good]
    assert len(mask)==row['possible_exponent_classes']
    ori=mask[:];stages=[]
    for mult in [12,17,19,23]:
        old=period.bound;period.bound*=mult
        mask=[k+t*old for k in mask for t in range(mult)]
        stages.append(stage:=dict(mod=period.bound,lifted=len(mask),steps=[]))
        for p,k in [(int(p),1) for p in primerange(2,3000)]+[(2,8),(3,5),(5,4),(7,4),(11,3),(13,3),(17,3),(19,3)]:
            full,d,good=period.constraint(a,b,c,zz,p,k)
            nxt=[i for i in mask if i%d in good]
            if len(nxt)<len(mask):
                stage['steps'].append(dict(p=p,k=k,period=full,projected_period=d,remaining=len(nxt)))
                mask=nxt
            if not mask:break
        if not mask:break
    rows.append(dict(abc=[a,b,c],anchor=x,original_classes=ori,stages=stages,possible_classes=len(mask)))
print(json.dumps(rows,indent=2))
