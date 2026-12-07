"""Combine exact rank bounds, prime-to-three torsion, projective flex counts, and local norm tests."""
import ast
import json
import math
import subprocess
from collections import Counter
from pathlib import Path
root=Path(__file__).resolve().parent
source=root / "raw.jsonl"
def integer(node):
    if isinstance(node,ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):
        return -integer(node.operand)
    raise ValueError("expected an integer")
def local_obstructions(b):
    bad=[]
    for p in range(2,b+1):
        if b%p or any(p%d==0 for d in range(2,math.isqrt(p)+1)):continue
        if any((z**3-z-210768)%p==0 for z in range(p)):continue
        m=b;e=0
        while m%p==0:m//=p;e+=1
        bad.append([p,e])
    return bad
rows=[];uncertain=[];groups=Counter()
for line in source.read_text().splitlines():
    raw=json.loads(line);u=raw['u'];v=raw['v']
    if 'pari' not in raw:
        uncertain.append([u,v]);continue
    t=ast.parse(raw['pari'],mode='eval').body.elts
    assert (u,v)==(integer(t[0]),integer(t[1]))
    disc=integer(t[3]);tors=integer(t[4]);lo,hi=integer(t[6]),integer(t[7]);groups[lo,hi]+=1
    if hi or math.gcd(tors,3)!=1:continue
    for p in (q for q in range(5,500) if all(q%i for i in range(2,math.isqrt(q)+1))):
        if disc%p==0:continue
        fx=json.loads(subprocess.check_output(["node",str(root.parent / "primitive-ratio-flex"/"projective.mjs"),str(u),str(v),str(p)],text=True))['result']
        if fx['flexes']==0:break
    else:raise ValueError((u,v))
    bad=local_obstructions(u+v)
    rows.append(dict(u=u,v=v,rank=[lo,hi],torsion_order=tors,good_prime=p,projective=fx,local_inert_factors=bad,everywhere_rational_local=all(e%3==0 for _,e in bad),everywhere_integral_local=not bad))
res=dict(total=sum(groups.values())+len(uncertain),finished=sum(groups.values()),unresolved=uncertain,rank_bounds={str(k):v for k,v in sorted(groups.items())},rank_zero_flex_exclusions=len(rows),everywhere_rational_locally_soluble=sum(r['everywhere_rational_local'] for r in rows),everywhere_integral_locally_soluble=sum(r['everywhere_integral_local'] for r in rows),rows=rows)
print(json.dumps(res,indent=2))
