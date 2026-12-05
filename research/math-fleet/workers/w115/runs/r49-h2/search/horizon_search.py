"""Explore H2 using exact abundance windows and certified adaptive tail inequalities."""
import sys
from functools import cache
from collections import Counter
# Primality filtering and subset enumeration are adapted from common.py in
# Mason Hargrave, Zenodo 24713536, proofs/verify-thmC. The full certificate
# verifier audit_certificate.py does not use probable-prime tests.
SMALLP = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)

def is_prime(n):
    """Miller-Rabin.  Deterministic for n < 3.3e24 (bases 2..41); for larger n a strong-probable-prime
    test with 20 bases.  Soundness note: a prime is NEVER reported composite, so using this to filter
    candidates can only ADD nodes to a search (never lose one)."""
    if n < 2: return False
    for p in SMALLP:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in SMALLP:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def subset_products(roots, limit, forbid=()):
    """All (d, D) with D a subset of roots (tuple), none of D in forbid, d = prod(D) <= limit."""
    rs = sorted(r for r in roots if r not in forbid)
    out = []
    def rec(i, d, D):
        out.append((d, D))
        for j in range(i, len(rs)):
            nd = d * rs[j]
            if nd > limit: break   # sorted ascending: later ones even bigger
            rec(j + 1, nd, D + (rs[j],))
    rec(0, 1, ())
    return out

is_prime=cache(is_prime)
z=65537
def solve(a0,A,e0,E,mandatory=(),acap=10000,ecap=1000):
    count=Counter();examples=[];maxM=0;maxk=0
    def visit(l,rs,n,d,B,J,path):
        nonlocal maxM,maxk
        count['nodes']+=1
        if count['nodes']>50000:raise ValueError('node limit')
        if any(p<=l and d%p for p in mandatory):
            count['forced']+=1;return
        if A and B>A or E and J+1>E:
            count['valuation']+=1;return
        a=max(a0,min(acap,16+32*((max(16,B)-16+31)//32)))
        e=max(e0,min(ecap,2*((J+2)//2)))
        na,ne=2**a,z**e
        if A and a>A or E and e>E:
            count['valuation']+=1;return
        ln=2*na*ne;ld=(na+1)*(ne+1)
        un=2*(2**A if A else 1)*(z**E if E else 1)
        ud=((2**A+1) if A else 1)*((z**E+1) if E else 1)
        if n*ud>un*d or not A and not E and n>=2*d:
            count['over']+=1;return
        gap=d*ln-n*ld
        if gap<=0:
            count['inside']+=1
            if len(examples)<2:examples.append((a,e,B,J,path))
            return
        k=2
        while True:
            m=max(l,d*ln*(2*len(rs)+4*k+4)//gap+1)
            if 2*m<=z**k:break
            k+=1
        maxM=max(maxM,m);maxk=max(maxk,k)
        if m.bit_length()>150:
            count['too_large']+=1; return
        for f,D in subset_products(rs,(m+1)//2):
            term=2*f;j=0
            while term<=m+1:
                b=max(1,(l//(term//2)+1).bit_length()-1);u=term<<(b-1)
                while u<=m+1:
                    p=u-1
                    if p>l and p!=z and is_prime(p):
                        visit(p,tuple(r for r in rs if r not in D)+(p,),n*u,d*p,B+b,J+j,path+(p,))
                    b+=1;u*=2
                j+=1;term*=z
        count['tail']+=1
    try:visit(2,(),1,1,0,0,())
    except ValueError as v:print(v)
    print(a0,A,e0,E,mandatory,acap,ecap,'Mbits',maxM.bit_length(),'k',maxk,dict(count),'examples',examples[:1],flush=True)
if __name__=='__main__' and len(sys.argv)>1:
    solve(*map(int,sys.argv[1:5]),(),*map(int,sys.argv[5:7]))
elif __name__=='__main__':
    for v in [(16,16,2,0,()), (48,0,2,2,(5,8681,49477)),(48,48,4,0,()),(80,0,4,0,()),(80,0,4,4,(17,)),(80,0,6,0,()),(80,0,16,0,())]:solve(*v)
