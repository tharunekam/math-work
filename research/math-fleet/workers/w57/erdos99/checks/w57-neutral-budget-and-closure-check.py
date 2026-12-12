#!/usr/bin/env python3
"""Independent exact arithmetic checks of two abstract interfaces, not Lean or geometric realizability."""
from fractions import Fraction as Q
from itertools import combinations
from collections import deque
import json, random, sys, hashlib

SEED=5712120737
rng=random.Random(SEED)

def dot(a,b): return sum((x*y for x,y in zip(a,b)),Q(0))
def projected_budget(b,g):
    inv=[1/x for x in g]
    B=dot(b,inv); C=dot(b,[x*y for x,y in zip(b,inv)])
    t=B/C if C else Q(0)
    v=[(1-t*x)/y for x,y in zip(b,g)]
    R=sum(inv)-(B*B/C if C else 0)
    return R,v

budget_cases=0; projected_witness_cases=0; inequality_cases=0
for n in range(1,9):
    for _ in range(250):
        h=Q(rng.randint(-10,10),rng.randint(1,10))
        a=[Q(rng.randint(-10,10),rng.randint(1,10)) for j in range(n)]
        g=[1+x*x for x in a]; b=[h-x for x in a]
        R,v=projected_budget(b,g)
        assert R>=0 and dot(b,v)==0 and sum(v)==R and dot(g,[x*x for x in v])==R
        budget_cases+=1
        if R>0: projected_witness_cases+=1
        for _ in range(4):
            c=[Q(rng.randint(-9,9),rng.randint(1,9)) for j in range(n)]
            C=sum((x*x/y for x,y in zip(b,g)),Q(0))
            if C:
                z=dot(b,c)/C
                c=[x-z*y/w for x,y,w in zip(c,b,g)]
            assert dot(b,c)==0
            assert sum(c)**2<=R*dot(g,[x*x for x in c])
            inequality_cases+=1

# A^T 1=0 forces every weak row to be neutral. F is injective by elementary row subtraction.
h=[Q(i,10) for i in range(4)]
I=[(0,2),(0,3),(0,4),(1,4)]
a=[sum(h[l:r])/(r-l) for l,r in I]
c=[4,1,-2,3]; D=20
F=[sum(c[j] for j,(l,r) in enumerate(I) if l<=i<r) for i in range(4)]
A=[sum((h[i]-a[j])*c[j] for j,(l,r) in enumerate(I) if l<=i<r) for i in range(4)]
assert A==[0]*4 and F==[3,6,2,1]
assert all(sum(h[i]-a[j] for i in range(l,r))==0 for j,(l,r) in enumerate(I))
# Conservative sufficient threshold: (1+h^2)^3 R^2 < D^2, using rational g=1+alpha^2.
Rvals=[]
for i in range(4):
    J=[j for j,(l,r) in enumerate(I) if l<=i<r]
    R,v=projected_budget([h[i]-a[j] for j in J],[1+a[j]**2 for j in J]); Rvals.append(str(R))
    assert (1+h[i]**2)**3*R**2<D**2

# Integer capacities (area measured in units of a common rational area scale).
def maxflow(cap,s,t):
    N=len(cap); residual=[row[:] for row in cap]; value=0
    while True:
        parent=[-1]*N; parent[s]=s; q=deque([s])
        while q and parent[t]<0:
            u=q.popleft()
            for v,w in enumerate(residual[u]):
                if w>0 and parent[v]<0:
                    parent[v]=u;q.append(v)
        if parent[t]<0: break
        v=t; inc=None
        while v!=s:
            u=parent[v];inc=residual[u][v] if inc is None else min(inc,residual[u][v]);v=u
        v=t
        while v!=s:
            u=parent[v];residual[u][v]-=inc;residual[v][u]+=inc;v=u
        value+=inc
    return value

def closure(n,weights,cap_site):
    atoms=list(weights.items()); s=0; t=1+len(atoms)+n; N=t+1
    C=[[0]*N for _ in range(N)]; total=sum(weights.values()); M=total+1
    for j,(mask,w) in enumerate(atoms,1):
        C[s][j]=w
        for i in range(n):
            if mask>>i&1: C[j][1+len(atoms)+i]=M
    for i in range(n): C[1+len(atoms)+i][t]=cap_site
    return total-maxflow(C,s,t)

def brute(n,weights,cap_site):
    return max(sum(w for b,w in weights.items() if b&~S==0)-cap_site*S.bit_count() for S in range(1<<n))

closure_cases=0; subset_cases=0
for n in range(1,8):
    for _ in range(150):
        weights={b:rng.randint(1,9) for b in range(1<<n) if rng.randrange(4)==0}
        cap_site=rng.randint(1,10)
        assert closure(n,weights,cap_site)==brute(n,weights,cap_site)
        closure_cases+=1; subset_cases+=1<<n
weights={1:2,6:1}
assert closure(3,weights,1)==brute(3,weights,1)==1
assert sum(weights.values())==3 and weights.get(0,0)==0
receipt={"scope":"abstract finite-sum and max-flow interface checks only; no Lean acceptance or geometric realizability", "python":sys.version.split()[0],"seed":SEED,"projected_budget_cases":budget_cases,"positive_budget_maximizers":projected_witness_cases,"neutral_inequality_cases":inequality_cases,"closure_cases":closure_cases,"exhaustive_subsets":subset_cases,"four_cut_example":{"intervals":I,"h":list(map(str,h)),"alpha":list(map(str,a)),"c":c,"F":F,"A":list(map(str,A)),"conservative_R":Rvals,"D":D},"abstract_spatial_deletion_example":{"atom_masks_and_weights":weights,"site_capacity":1,"max_deficit":1,"empty_and_full_deficit":0},"discrepancies":0,"script_sha256":hashlib.sha256(open(__file__,'rb').read()).hexdigest(),"exit":0}
print(json.dumps(receipt,indent=2))
