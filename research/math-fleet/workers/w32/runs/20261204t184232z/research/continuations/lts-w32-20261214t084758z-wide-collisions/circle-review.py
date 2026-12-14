from itertools import product
from math import gcd, prod
from functools import reduce
A=[(-17,-7),(13,18),(-10,22)]
B=[(1,45),(-11,25),(-48,-3)]
blocks=[(7,2,4,[2,4],[1,6]),(13,3,9,[1,9,10,11],[3,6,7,8]),(19,7,11,[0,5,6,7,11,12],[0,1,5,8,13,18]),(31,5,25,[0,7,9,10,18,19,21,26,28,29],[1,4,5,11,16,17,20,22,28,30]),(61,13,47,[1,6,12,14,19,20,26,28,32,35,39,41,46,50,51,52,54,57,59,60],[0,3,5,9,18,19,22,24,25,31,32,33,35,37,42,46,50,53,56,59])]
def norm(a,b=(0,0)):
    x,y=(a[0]-b[0],a[1]-b[1]); return ((2*x-y)**2+3*y*y)//4
P=prod(z[0] for z in blocks)
assert len(set(A+B))==6
R2=max(map(norm,A+B)); assert R2==2169 and 4*R2<P
pal=sorted({norm(a,b) for a,b in product(A,B)})
assert pal==[13,397,793,868,1101,1119,1197,2092,2881] and reduce(gcd,pal)==1
counts=[]
for p,r,s,S,T in blocks:
    assert (r*r+r+1)%p==(s*s+s+1)%p==0 and r!=s
    assert len(S)==len(T)
    assert any(L%p==0 for L in pal)
    assert all(((x+r*y)%p in S)!=((x+s*y)%p in T) for x,y in A+B)
    u,v=(A[0][0]+r*A[0][1])%p,(A[0][0]+s*A[0][1])%p
    counts.append(sum(((x in S)!=(y in T)) and (u-x)*(v-y)%p==2092%p for x,y in product(range(p),repeat=2)))
assert counts[:2]==[1,1]
assert [norm(A[0],b) for b in B].count(2092)==1
lo=91**6; hi=3**3*2092**3; diam=min(4*R2,4*2092)**3
assert hi<lo<=diam
print('palette',pal,'radius2',R2,'P',P,'local counts',counts,'exact comparisons',hi,lo,diam)
