# Exact attaining configuration for the 50-prime wheel of generation 59.
# Prime inventory and recurrence/fast-doubling comparison adapted from its two wheel verifiers.
from itertools import product
from collections import Counter
from math import prod,isqrt
import json
Q=(5,7,11,13); D=12*prod(Q); H=4; T=3
u=[0,1,1,1]
a=[0,0,1,1,1,1]; E=[[1]*6]+[[0]*6 for _ in range(3)]
b=[0]*6+[1]*4; F=[[0]*5+[1]+[0]*4]+[[0]*4+[1,1]+[0]*4 for _ in range(3)]
c=[0]*7+[1]*5; G=[[0]*4+[1,1,1]+[0]*5]+[[0]*6+[1]+[0]*5 for _ in range(3)]
weights=lambda v,M:[4*t+sum(row[i] for row in M) for i,t in enumerate(v)]
w=[weights(a,E),weights(b,F),weights(c,G)]
assert w==[[1,1,5,5,5,5],[0,0,0,0,3,4,4,4,4,4],[0,0,0,0,1,1,4,4,4,4,4,4]]
AB=[divmod(t,10) for t in [0,1,4,10,14]]; AC=[divmod(t,12) for t in [0,1]]
K={(i,j,k):(12-w[0][i]-w[1][j]-w[2][k])//4 for i,j,k in product(range(6),range(10),range(12)) if w[0][i]+w[1][j]+w[2][k]<9}
assert len(K)==292
r={x:h-AB.count(x[:2])-AC.count((x[0],x[2])) for x,h in K.items()}
base_lost=sum(v<=0 for v in r.values())
# Exact-spent knapsack with backtracking: BC cylinders form a disjoint partition.
dp={0:(0,[])}
for j,k in product(range(10),range(12)):
    nxt={}
    for used,(gain,atoms) in dp.items():
        for t in range(7-used):
            score=gain+sum(0<r.get((i,j,k),0)<=t for i in range(6))
            if used+t not in nxt or score>nxt[used+t][0]: nxt[used+t]=(score,atoms+[(j,k)]*t)
    dp=nxt
score,BC=max(dp.values(),key=lambda v:v[0]);assert len(BC)==6
r={x:v-BC.count(x[1:]) for x,v in r.items()}
full=[x for x,v in r.items() if v==1][:2];assert len(full)==2
assert len(K)-base_lost-score-2==204
assert sum(v-full.count(x)>0 for x,v in r.items())==204
rows=[]
def unary(v):return [(i+1,) for i,t in enumerate(v) for _ in range(t)]
def edge(M):return [(i+1,j+1) for i,row in enumerate(M) for j,t in enumerate(row) for _ in range(t)]
def add(S,ps,cells):
    assert len(ps)==len(cells)
    rows.extend((p,P,S,y) for (p,P),y in zip(ps,cells))
def one(xs):return [tuple(t+1 for t in x) for x in xs]
add((5,),[(5,20),(11,10),(31,30)],unary(u))
add((7,),[(13,28),(29,14),(211,42),(421,84)],unary(a))
add((13,),[(79,78),(233,52),(521,26),(859,78),(135721,156)],unary(c))
add((5,7),[(71,70),(911,70),(141961,140),(21211,210),(767131,210),(8288823481,420)],edge(E))
add((5,13),[(131,130),(1951,390),(2081,130),(2731,390),(24571,130),(866581,390)],edge(G))
add((11,),[(89,44),(199,22),(19801,132),(9901,66)],unary(b))
add((5,11),[(661,220),(474541,220),(331,110),(39161,110),(86461,660),(900241,660),(518101,660)],edge(F))
add((7,11),[(4621,462),(229769,154),(988681,308),(9321929,154),(19630381,462)],one(AB))
add((7,13),[(640457,1092),(741469,364)],one(AC))
add((11,13),[(857,1716),(8581,572),(48049,1716),(301159,858),(1957099,286),(2120119,286)],one(BC))
add((7,11,13),[(8009,4004),(5399393,12012)],one(full))
assert len(rows)==50==len({p for p,_,_,_ in rows})
reps={tuple(s%q for q in Q):s for s in range(1,D,12) if all(s%q for q in Q)}
assert len(reps)==2880
for x in product(*(range(1,q) for q in Q)):assert x in reps
periods=[]
for p,P,S,y in rows:
    assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
    assert D%P==0 and tuple(q for q in Q if P%q==0)==S
    a0,b0=0,1;seq=[]
    for j in range(P):
        seq.append(a0);a0,b0=b0,(a0+b0)%p
        assert (a0,b0)!=(0,1) or j==P-1
    assert (a0,b0)==(0,1);periods.append(seq)
def fd(n,p):
    if not n:return 0,1
    x,y=fd(n//2,p);c=x*(2*y-x)%p;d=(x*x+y*y)%p
    return (d,(c+d)%p) if n%2 else (c,d)
def project(x,S):return tuple(x[Q.index(q)] for q in S)
result=[];checks=0
for m in (2,6):
    residues=[]
    for (p,P,S,y),seq in zip(rows,periods):
        vals={}
        for x,s in reps.items():
            f=seq[m*s%P];key=project(x,S)
            assert f!=0 and f==fd(m*s,p)[0] and vals.setdefault(key,f)==f
            checks+=1
        assert len(vals)==len(set(vals.values()))==prod(q-1 for q in S)
        residues.append(vals[y])
    minima={};bases={}
    for x,s in reps.items():
        hits=[]
        for (p,P,S,y),seq,v in zip(rows,periods,residues):
            hit=seq[m*s%P]==v
            assert hit==(project(x,S)==y);hits.append(hit)
        h,i,j,k=(v-1 for v in x);z=(i,j,k)
        base=u[h]+a[i]+E[h][i]+b[j]+F[h][j]+c[k]+G[h][k]
        extra=AB.count((i,j))+AC.count((i,k))+BC.count((j,k))+full.count(z)
        assert sum(hits[:35])==base and sum(hits)==base+extra
        minima[z]=min(minima.get(z,100),sum(hits));bases[z]=min(bases.get(z,100),base)
    assert len(minima)==720
    for i,j,k in minima:
        z=i,j,k
        assert bases[z]==(3+w[0][i]+w[1][j]+w[2][k])//4
        assert (minima[z]<3)==(z in K and r[z]-full.count(z)>0)
    assert sum(v<3 for v in minima.values())==204
    result.append({'multiplier':m,'base_good':sum(v<3 for v in bases.values()),'good':sum(v<3 for v in minima.values()),'residues':residues})
assert checks==288000
print(json.dumps({'predicate_checks':checks,'primes':len(rows),'AB':AB,'AC':AC,'BC':BC,'full':full,'base_lost':base_lost,'BC_lost':score,'parities':result},indent=2))
