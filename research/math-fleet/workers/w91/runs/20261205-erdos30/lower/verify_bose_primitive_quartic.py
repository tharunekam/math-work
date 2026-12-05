from itertools import product
from math import gcd
import json
import sympy as sy


# Elements of F_q are encoded with the least significant base-p digit
# as their constant coefficient in the lexicographically first monic
# irreducible polynomial found below. Members of F_(q^2) are pairs (a,b)
# representing a+b*x modulo x^2-t*x+n.


def verify(q):
    (p,k), = sy.factorint(q).items()
    z=sy.symbols("z")
    def ds(a):
        return [(a//p**i)%p for i in range(k)]
    vals=[ds(a) for a in range(q)]
    def enc(A):
        return sum((v%p)*p**i for i,v in enumerate(A))
    if k>1:
        for coeff in product(range(p),repeat=k):
            if coeff[0] and sy.Poly(z**k+sum(v*z**i for i,v in enumerate(coeff)),z,modulus=p).is_irreducible:break
    else: coeff=(0,)
    def mult(a,b):
        s=[0]*(2*k-1)
        for i,v in enumerate(vals[a]):
            for j,w in enumerate(vals[b]): s[i+j]+=v*w
        for i in range(2*k-2,k-1,-1):
            for j,v in enumerate(coeff):s[i-k+j]-=v*s[i]
        return enc(s[:k])
    add=[[enc([v+w for v,w in zip(A,B)]) for B in vals] for A in vals]
    mul=[[mult(a,b) for b in range(q)] for a in range(q)]
    neg=[enc([-v for v in A]) for A in vals]
    def sub(a,b):return add[a][neg[b]]
    M=q*q-1
    def rootpowers(t,n):
        X=(0,1); aa=[]
        while True:
            aa.append(X)
            a,b=X
            X=(neg[mul[n][b]],add[a][mul[t][b]])
            if X==(0,1):return aa
            if len(aa)>=M:return []
    found=[]
    for t in range(1,q):
        t2=mul[t][t]
        for n in range(1,q):
            F=sub(sub(sub(mul[n][t2],mul[n][n]),n),t)
            old=add[add[sub(mul[t][t2],mul[5%p][mul[n][t]])][n]][mul[n][n]]
            if F or not old:continue
            pw=rootpowers(t,n)
            if len(pw)!=M:continue
            def exponent(i):
                return pw[(i-1) % M]
            for endpoint, middle in ((2*q,q+2),(2*q+1,2),(2*q+2,q+1)):
                u,v=exponent(endpoint)
                h,j=exponent(middle)
                assert mul[sub(u,1)][j] == mul[sub(h,1)][v]
                assert 0 < middle < endpoint < M
            D=sorted((i+1)%M for i,(a,b) in enumerate(pw) if b==1)
            assert len(D)==q
            gap=max((D[(i+1)%q]-D[i])%M-1 for i in range(q))
            assert gap>=2*q+2
            found.append((t,n,gap))
    other = None
    if not found:
        best = 0
        for t in range(q):
            for n in range(1,q):
                pw = rootpowers(t,n)
                if len(pw)!=M: continue
                D=sorted((i+1)%M for i,(a,b) in enumerate(pw) if b==1)
                gap=max((D[(i+1)%q]-D[i])%M-1 for i in range(q))
                if gap>best: best, other = gap, [t,n,gap]
    return dict(q=q, primitive_conjugate_pairs_off_old_curve=len(found),
                example=found[:1], minimum_gap_on_slice=min((v[2] for v in found),default=None),
                maximum_gap_on_slice=max((v[2] for v in found),default=None),
                best_unrestricted_if_slice_empty=other)


print(json.dumps([verify(q) for q in (4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53,59,61,64,67,71,73,79,81)]))
