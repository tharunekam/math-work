"""Replay the moving stripe on multiples of 1680, including all hierarchical repairs."""
import json
from math import gcd
from pathlib import Path

here=Path(__file__).parent
data=json.loads((here/"stripe-1680-hierarchical.json").read_text())
base=json.loads((here/"stripe-1680-base.json").read_text())
rows=data["rows"]
m,M=1,6
for p,e,a,b,c,g in rows:
    assert p>1 and gcd(M,p)==1 and 0<=c<e
    assert pow(g,e,p)==1 and pow(g,a,p)==2 and pow(g,b,p)==3
    residue=-pow(g,-c,p)%p
    m+=M*((residue-m)*pow(M,-1,p)%p)
    M*=p
assert str(m)==data["seed"] and str(M)==data["modulus"]
assert m>max(r[0] for r in rows) and m%6==1
assert all(row in rows for row in base["old"])
assert all(5040%e==0 for p,e,a,b,c,g in base["old"])
coarse=[[k,l] for l in (0,1680,3360) for k in range(5040)
        if all((a*k+b*l)%e!=c for p,e,a,b,c,g in base["old"])]
assert coarse==base["holes"] and len(coarse)==45

def gaps(k,l,H,n):
    # A row can cover a whole child exactly when its character is periodic
    # under each of the two child lattice generators.
    accepted=[row for row in rows if row[2]*H*n%row[1]==0 and row[3]*H*n%row[1]==0]
    return [(k+H*u,l+H*v) for u in range(n) for v in range(n)
            if not any((a*(k+H*u)+b*(l+H*v))%e==c for p,e,a,b,c,g in accepted)]

def walk(k,l,H,node):
    n=node["n"]
    children={tuple(t["anchor"]):t for t in node["children"]}
    out=[]
    for x,y in gaps(k,l,H,n):
        t=children.get((x,y))
        out.extend(walk(x,y,H*n,t) if t else [[x,y,H*n]])
    return out

unclosed=[]
remaining=[]
trees={t["index"]:t for t in data["trees"]}
for i,(k,l) in enumerate(coarse):
    if any(not gaps(k,l,5040,n) for n in data["steps"]):
        continue
    missing=walk(k,l,5040,trees[i]) if i in trees else [[k,l,5040]]
    if missing:
        unclosed.append(i)
        remaining.extend(missing)
assert unclosed==data["replay"]["original_unclosed"]
assert remaining==data["replay"]["remaining_fine_cells"]
assert not unclosed and not remaining, "the complete stripe must leave zero residuals"
print(len(rows),"compatible ordinary factors;",len(str(m)),"digits in CRT representative")
print("initial coarse cells",3*5040,"unresolved coarse indices",unclosed)
print("unresolved finer cells (k,l,common step)",remaining)
