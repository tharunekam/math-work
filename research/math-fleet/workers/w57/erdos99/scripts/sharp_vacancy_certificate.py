from fractions import Fraction as F
from itertools import combinations
norm=lambda x:max(abs(x[0]),abs(x[1]),abs(x[0]+x[1]))
sub=lambda x,y:(x[0]-y[0],x[1]-y[1])
rot=lambda x:(-x[1],x[0]+x[1])
V=sorted((i,j) for i in range(-2,3) for j in range(-2,3) if 1<=norm((i,j))<=2)
E=[(x,y) for x,y in combinations(V,2) if norm(sub(x,y))==1]
c=[16,16,-16,-1,-17,17,1,-1,-17,-1,17,-9,-9,-10,42,10,-11,1,-1,-10,42,11,21,55,-11,10,-11,21,11,55,-55,-55,-44,44,-11,44]
B=[[F(x,144) for x in c]]
for i in range(5):
    row=[F(0)]*36
    for (x,y),v in zip(E,B[-1]):
        row[E.index(tuple(sorted((rot(x),rot(y)))))] = v
    B.append(row)
G=[[sum(x*y for x,y in zip(a,b)) for b in B] for a in B]
print('Gram',G[0])
assert all(G[i][j]==G[0][(j-i)%6] for i in range(6) for j in range(6))
a,b,c,d,_,_=G[0]
assert G[0]==[a,b,c,d,c,b]
lam=[a+2*b+2*c+d,a+b-c-d,a-b-c+d,a-2*b+2*c-d]
print('eigenvalues',lam,'max',max(lam))
assert lam==[F(3,4),F(5,24),F(5,2),F(11,9)]
for k,row in enumerate(B):
    e=(1,0)
    for _ in range(k): e=rot(e)
    dot=lambda x,y:F(x[0]*y[0]+x[1]*y[1])+F(x[0]*y[1]+x[1]*y[0],2)
    for v in V:
        for u in [(1,0),(0,1)]:
            actual=sum(coef*dot(sub(y,x),u)*((v==y)-(v==x)) for (x,y),coef in zip(E,row))
            expected=dot(e,u)*(F(v==e)-F(norm(v)==1,6))
            assert actual==expected,(k,v,u,actual,expected)
print('all radial identities passed')
P=[v for v in [(i,j) for i in range(-2,3) for j in range(-2,3)] if 1<=norm(v)<=2 and 1<=norm(sub(v,(1,0)))<=2]
print('candidate centers',P)
for sep,expected_max,expected_count in [(3,3,46),(4,2,17),(5,1,13)]:
    good=[s for k in range(len(P)+1) for s in combinations(P,k) if all(norm(sub(a,b))>=sep for a,b in combinations(s,2))]
    best=max(map(len,good))
    print('sep',sep,'max multiplicity',best,'witness',next(s for s in good if len(s)==best),'count feasible',len(good))
    assert (best,len(good))==(expected_max,expected_count)
