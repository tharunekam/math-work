"""Exact finite checks for the 2m-2 bound and isolated-edge obstructions."""
from collections import Counter
from itertools import combinations_with_replacement
import json

def is_b3(a):
    sums=[sum(q) for q in combinations_with_replacement(a,3)]
    return len(sums)==len(set(sums))

def replay(a,t):
    a=sorted(set(a)); m=len(a)
    assert is_b3(a)
    d={x-y for x in a for y in a}
    assert t not in d
    s=Counter(x+y for x in a for y in a)
    r=Counter()
    for x,n in s.items():
        for y,k in s.items(): r[x-y]+=n*k
    for u,n in r.items():
        if u not in d: assert n<=max(2*m-2,0)
    sums=set(s)
    edges=sorted((u,u+t) for u in sums if u+t in sums)
    vertices=[v for e in edges for v in e]
    return {"m":m,"diameter":max(a)-min(a),"R4":r[t],
            "edges":len(edges),"isolated":len(vertices)==len(set(vertices))}

rows=[]
for k in range(3,13):
    base=20*k; c=base**(k+1)
    y=[0]+[base**j for j in range(1,k)]+[-k]
    z=[c-y[i-1]-y[i]-(i-1) for i in range(1,k+1)]
    a=y+z
    row=replay(a,1)
    assert row["m"]==2*k+1 and row["R4"]==4*k
    assert row["edges"]==k and row["isolated"]
    rows.append({"k":k,**row})
even=replay([0,100,102,203],1)
assert even["R4"]==6
checked=0
for mask in range(1<<13):
    a=[i for i in range(13) if mask>>i&1]
    if not is_b3(a): continue
    checked+=1
    m=len(a); d={x-y for x in a for y in a}
    s=Counter(x+y for x in a for y in a)
    r=Counter()
    for x,n in s.items():
        for y,k in s.items(): r[x-y]+=n*k
    assert all(n<=max(2*m-2,0) for t,n in r.items() if t not in d)
print(json.dumps({"scope":"exact_finite_diagnostic_not_formal_proof",
 "bound":"R4(t)<=max(2m-2,0) for off-difference t",
 "all_B3_subsets_0_through_12":checked,"cycle_family":rows,
 "even_sharpness":{"A":[0,100,102,203],"t":1,**even},"exit_status":0},indent=2))
