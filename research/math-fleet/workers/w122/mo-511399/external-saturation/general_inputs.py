from fractions import Fraction as Q
from math import lcm,prod
from pathlib import Path
import json,sys
def emit(roots,points,steps,file):
    roots=tuple(map(Q,roots));u=lcm(*(e.denominator for e in roots));e=[int(u*u*z) for z in roots]
    ps=[(Q(x)*u*u,Q(y)*u**3) for x,y in points];assert all(y*y==prod(x-r for r in e) for x,y in ps)
    print(*e,len(ps),0,len(steps),3,*(q for P in ps for q in P),*(q for z in e for q in (z,0,0)),
          *(z for r in steps for z in (r['mask']%2**len(ps),r['basis_index'],0)),file=file)
    return e
def main():
    sources=list(map(json.loads,open('rank12-global2.jsonl')))+list(map(json.loads,open('rank7-global2.jsonl')))
    upgrade=Path('icarm-4307-strong.jsonl')
    if upgrade.exists() and upgrade.stat().st_size:
        r=json.loads(upgrade.read_text());sources=[r if s['id']==r['id'] else s for s in sources]
    names={}
    with open('external-sat-input.txt','w') as f:
        for r in sources:
            if not r['steps']:continue
            e=emit(r['roots'],r['final_points'],r['steps'],f);names[r['id']]=e
    Path('external-sat-labels.json').write_text(json.dumps(names,indent=2)+'\n')
    print(len(sources),'sources',len(names),'enlarged')
if __name__=='__main__':main()
