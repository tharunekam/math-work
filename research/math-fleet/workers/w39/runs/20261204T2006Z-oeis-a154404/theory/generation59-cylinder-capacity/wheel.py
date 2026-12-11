# W39 g59: sharp 40-prime wheel witness, independent exact recurrence + doubling.
from itertools import product
from math import isqrt,prod
import json
Q=(5,7,11,13);D=12*prod(Q);H=4;T=3;L=9
u=[0,1,1,1]
a=[0]*4+[2,2];E=[[1]*6,[0]*6,[0]*6,[0]*6]
b=[0]*7+[1,2,1];F=[[0]*6+[0,0,0,1],[0]*6+[1,0,0,1],[0]*6+[1,0,0,1],[0]*6+[1,0,0,1]]
c=[0]*9+[2,2,1];G=[[0]*7+[1,1,0,0,1]]+[[0]*11+[1] for _ in range(3)]
extra=[(0,7),(1,7),(2,7),(3,6),(3,7)]
weights=lambda v,m:[4*w+sum(row[i] for row in m) for i,w in enumerate(v)]
assert [weights(a,E),weights(b,F),weights(c,G)]==[[1,1,1,1,9,9],[0,0,0,0,0,0,3,4,8,8],[0,0,0,0,0,0,0,1,1,8,8,8]]
def unary(v):return [(i+1,) for i,x in enumerate(v) for _ in range(x)]
def edge(m):return [(i+1,j+1) for i,row in enumerate(m) for j,x in enumerate(row) for _ in range(x)]
rows=[]
def add(support,primes_periods,cells):
    assert len(primes_periods)==len(cells)
    rows.extend((p,P,support,cell) for (p,P),cell in zip(primes_periods,cells))
add((5,),[(5,20),(11,10),(31,30)],unary(u))
add((7,),[(13,28),(29,14),(211,42),(421,84)],unary(a))
add((13,),[(79,78),(233,52),(521,26),(859,78),(135721,156)],unary(c))
add((5,7),[(71,70),(911,70),(141961,140),(21211,210),(767131,210),(8288823481,420)],edge(E))
add((5,13),[(131,130),(1951,390),(2081,130),(2731,390),(24571,130),(866581,390)],edge(G))
add((11,),[(89,44),(199,22),(19801,132),(9901,66)],unary(b))
add((5,11),[(661,220),(474541,220),(331,110),(39161,110),(86461,660),(900241,660),(518101,660)],edge(F))
add((7,11),[(4621,462),(229769,154),(988681,308),(9321929,154),(19630381,462)],[(i+1,j+1) for i,j in extra])
assert len(rows)==40 and len({p for p,_,_,_ in rows})==40
reps={tuple(s%q for q in Q):s for s in range(1,D,12) if all(s%q for q in Q)}
assert len(reps)==2880
for x in product(*(range(1,q) for q in Q)):assert x in reps
periods=[]
for p,P,support,cell in rows:
    assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    assert D%P==0 and tuple(q for q in Q if P%q==0)==support
    x,y=0,1;seq=[]
    for k in range(P):
        seq.append(x);x,y=y,(x+y)%p
        assert (x,y)!=(0,1) or k==P-1
    assert (x,y)==(0,1);periods.append(seq)
def fd(n,p):
    if n==0:return 0,1
    x,y=fd(n//2,p);r=x*(2*y-x)%p;s=(x*x+y*y)%p
    return (s,(r+s)%p) if n%2 else (r,s)
def project(x,support):return tuple(x[Q.index(q)] for q in support)
result=[];checks=0
for m in (2,6):
    maps=[];residues=[]
    for (p,P,S,cell),seq in zip(rows,periods):
        mapping={}
        for x,s in reps.items():
            f=seq[(m*s)%P];k=project(x,S)
            assert f==fd(m*s,p)[0] and f!=0
            if k in mapping:assert f==mapping[k]
            else:mapping[k]=f
            checks+=1
        assert len(mapping)==prod(q-1 for q in S)==len(set(mapping.values()))
        maps.append(mapping);residues.append(mapping[cell])
    minima={};base={};certified=0
    w=[weights(a,E),weights(b,F),weights(c,G)]
    for x,s in reps.items():
        hits=[]
        for (p,P,S,cell),seq,r in zip(rows,periods,residues):
            hit=seq[(m*s)%P]==r
            assert hit==(project(x,S)==cell);hits.append(hit)
        h,i,j,k=(v-1 for v in x);z=(i,j,k)
        actual=sum(hits);actualbase=sum(hits[:35])
        assert actualbase==u[h]+a[i]+E[h][i]+b[j]+F[h][j]+c[k]+G[h][k]
        assert actual==actualbase+extra.count((i,j))
        minima[z]=min(minima.get(z,100),actual);base[z]=min(base.get(z,100),actualbase)
    assert len(minima)==720
    for i,j,k in minima:
        if w[0][i]+w[1][j]+w[2][k]+4*extra.count((i,j))<L:
            certified+=1;assert minima[i,j,k]<T
    result.append({'multiplier':m,'base_good':sum(v<T for v in base.values()),'good':sum(v<T for v in minima.values()),'certified':certified,'residues':residues})
    assert result[-1]['base_good']==288 and result[-1]['good']==certified==250
assert checks==230400
print(json.dumps({'predicate_checks':checks,'primes':len(rows),'parities':result},indent=2))
