"""Two exact integer evaluations of every quoted minor, independent of Gaussian integration."""
from itertools import combinations, product
from math import factorial, comb, prod
from fractions import Fraction
from functools import lru_cache

def coordinates(n,mode):
    # Both arrays have zero column sums. For the indefinite test use independent
    # positive and negative coordinate directions: B=U diag(1,-1,1) U^T.
    a=[[((3*i*i+2*i+1)%11)-5,((i*i+4*i+3)%7)-3,((7*i+1)%13)-6] for i in range(n-1)]
    a.append([-sum(r[k] for r in a) for k in range(3)])
    if mode=='positive': b=a
    elif mode=='indefinite': b=[[x,-y,z] for x,y,z in a]
    else: b=[[r[1]+r[2],r[0]-r[2],2*r[0]] for r in a]
    return a,b

def polys(v):
    e=[{(0,0,0):1}]
    for row in v:
        e.append({})
        for k in range(len(e)-1,0,-1):
            for key,t in e[k-1].items():
                for j,c in enumerate(row):
                    new=list(key);new[j]+=1;new=tuple(new)
                    e[k][new]=e[k].get(new,0)+t*c
    return e

def inner(a,b):
    return sum(t*b.get(key,0)*prod(factorial(k) for k in key) for key,t in a.items())

def permanent(a):
    n=len(a);values={0:1}
    for row in a:
        nxt={}
        for x,t in values.items():
            for j,y in enumerate(row):
                bit=1<<j
                if not x&bit: nxt[x|bit]=nxt.get(x|bit,0)+t*y
        values=nxt
    return values[(1<<n)-1]

checks=0
for n in range(3,8):
    for mode in ['positive','indefinite','nonsymmetric']:
        a,b=coordinates(n,mode)
        cross=[[sum(x*y for x,y in zip(row,col)) for col in b] for row in a]
        if mode=='indefinite' and n>=4:
            # A negative principal 2x2 minor certifies genuine indefinite inertia.
            assert any(cross[i][i]*cross[j][j]-cross[i][j]**2<0 for i,j in combinations(range(n),2))
        for r in range(3):
            m=n-r
            kept=list(combinations(range(n),m))
            ea={I:polys([a[i] for i in I]) for I in kept}
            eb={J:polys([b[j] for j in J]) for J in kept}
            for I in kept:
                for J in kept:
                    actual=permanent([[1-n*cross[i][j] for j in J] for i in I])
                    calc=sum((-n)**k*factorial(m-k)*inner(ea[I][k],eb[J][k]) for k in range(m+1))
                    assert actual==calc
                    checks+=1
# Univariate occupancy moments against direct enumeration of all phase-sum summands.
# The discrete Fourier constant of a monomial is 1 exactly when all slot counts agree.
for M,k in product(range(1,6),range(0,7)):
    @lru_cache(None)
    def occ(slots,left):
        if slots==0:return int(left==0)
        return sum(comb(left,a)**2*occ(slots-1,left-a) for a in range(left+1))
    counts={}
    for word in product(range(M),repeat=k):
        t=tuple(word.count(i) for i in range(M));counts[t]=counts.get(t,0)+1
    exact=Fraction(occ(M,k),M**k)
    distinct=prod(range(M-k+1,M+1)) if M>=k else 0
    assert exact==Fraction(sum(v*v for v in counts.values()),M**k)
    assert Fraction(factorial(k)*distinct,M**k)<=exact<=factorial(k)
print('Independent subset-permanent / formal Wick comparisons:',checks)
print('Positive, genuinely indefinite and nonsymmetric crossed kernels; all deletion sets through size two.')
print('Thirty-five exact finite phase-counting moment checks passed.')
