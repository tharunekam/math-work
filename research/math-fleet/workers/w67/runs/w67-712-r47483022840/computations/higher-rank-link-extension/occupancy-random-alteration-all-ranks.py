from math import comb, factorial
from fractions import Fraction
from itertools import combinations

def histogram(r):
    # Number of parent words by support s and minimum positive occupancy >= m.
    k=r+1
    H={}
    for m in range(1,k+1):
        prev=[0]*(k+1);prev[0]=1
        for s in range(1,min(r,k//m)+1):
            cur=[sum(comb(n,j)*prev[n-j] for j in range(m,n+1)) for n in range(k+1)]
            H[s]=H.get(s,0)+comb(r,s)*cur[k]
            prev=cur
    return H

def bound(r,t,D,H):
    k=r+1
    # exact numerator over k*r**r * D**r
    den=k*r**r*D**r
    num=t*k*r**r*D**(r-1)+sum(v*(D-t)**s*D**(r-s) for s,v in H.items())
    return Fraction(num,den)

def comps(n,q):
    if q==1: yield (n,);return
    for i in range(n+1):
        for a in comps(n-i,q-1): yield (i,)+a

for r in range(3,9):
    direct={}
    for b in comps(r+1,r):
        pos=[x for x in b if x];s=len(pos)
        w=factorial(r+1)
        for x in b:w//=factorial(x) # sequential exact divisions
        direct[s]=direct.get(s,0)+min(pos)*w
    assert direct==histogram(r),(r,direct,histogram(r))
print('exact DP/direct match ranks 3..8')
for r in [14,16,20,24,32,40,50,64,100,128]:
    H=histogram(r);D=1000
    v,t=min((bound(r,t,D,H),t) for t in range(D+1))
    classic=Fraction((r-1)**(r-1),r**(r-1))
    print(r,t,float(v),float(classic), 'floor lower',int((1-v)*10**9),flush=True)
