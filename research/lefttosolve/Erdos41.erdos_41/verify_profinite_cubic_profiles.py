"""Exact integer checks; no floating point FFT and no finite minimax search.
Requires NumPy. Counts are small enough for signed int64 (at most Q**3).
"""
import numpy as np

def cyclic(a,b):
    n=len(a)
    c=np.convolve(a,b)
    c[:n-1]+=c[n:]
    return c[:n]

def counts(q,u):
    freq=np.bincount([(x*x*x+u*x)%q for x in range(q)],minlength=q).astype(np.int64)
    return cyclic(cyclic(freq,freq),freq)

local=0
residues=0
pure=0
lift=0
for p in [5,11,17,23,29,41,47,53,59,71,83,89,101]:
    for u in range(1,p):
        r=counts(p,u)
        assert sum(r)==p**3 and all(r%p==0) and max(r)>=p*p+p
        residues+=len(r)
    if p<=29:
        q=p*p
        for u in range(q):
            r=counts(q,u)
            assert sum(r)==q**3
            assert max(r)>=p**4+p**3-p**2
            if u%p==0:
                assert r[0]==max(r)==p**4+p**3-p**2
                pure+=1
            else:
                base=counts(p,u%p)
                assert np.array_equal(r.reshape(p,p).sum(axis=0),base*p**3)
                assert max(r)>=p**4+p**3
                lift+=1
            local+=1
# Exact CRT of two independent polynomials, one pure mod 5, one nonpure mod 11.
p,r=5,11
q1,q2=p*p,r*r
Q=q1*q2
f1=counts(q1,5)
f2=counts(q2,2)
a=np.bincount([((q2*pow(q2,-1,q1)*((x**3+5*x)%q1))+(q1*pow(q1,-1,q2)*((x**3+2*x)%q2)))%Q for x in range(Q)],minlength=Q).astype(np.int64)
C=cyclic(cyclic(a,a),a)
assert all(C[s]==f1[s%q1]*f2[s%q2] for s in range(Q))
assert max(C)==max(f1)*max(f2)
print(dict(prime_residue_checks=residues,prime_square_laws=local,pure_laws=pure,nonpure_lifts=lift,crt_output_checks=Q))
# Lower-degree reductions with p-adic cubic coefficients.
low=0
for p in [5,11,17,23,29]:
    q=p*p
    for a,b in [(0,0),(0,1),(0,p),(1,0),(2,3),(p,1),(p,p)]:
        for c in [0,1,p,2*p]:
            freq=np.bincount([(p*x**3+a*x*x+b*x+c)%q for x in range(q)],minlength=q).astype(np.int64)
            r=cyclic(cyclic(freq,freq),freq)
            if a%p==0 and b%p!=0:
                assert all(r==q*q)
            else:
                assert max(r)>=p**4+p**3-p**2
            low+=1
print(dict(lower_degree_laws=low))
