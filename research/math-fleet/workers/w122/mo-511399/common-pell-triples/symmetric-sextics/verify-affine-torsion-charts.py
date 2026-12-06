"""Extend the integral-chart torsion exclusion to all thirteen polynomial abscissas."""
from pathlib import Path
from runpy import run_path
from itertools import combinations
from math import gcd,prod
import json
from sympy import Poly,cancel,factorint,resultant

root_dir=Path(__file__).resolve().parent
prior=run_path(str(root_dir/'verify-regular-torsion-charts.py'))
t,E,F,branches=(prior[x] for x in ('t','E','F','branches'))
bounds,homogeneous=(prior[x] for x in ('bounds','homogeneous'))
all_rows=list(prior['int_rows'])
new=[]
for coeffs in json.loads((root_dir/'affine-section-coordinates.json').read_text()):
    Z=Poly.from_list(coeffs,t).as_expr()
    for j,r in enumerate(branches):
        s,w=branches[(j+1)%3],branches[(j+2)%3]
        num,den=map(lambda f:Poly(f,t),cancel(r+(r-s)*(r-w)/(Z-r)).as_numer_denom())
        D=prior['coefficients'](den)
        padding=den.degree()+16-num.degree()
        assert padding in (0,2)
        N=(0,)*padding+prior['coefficients'](num)
        # Homogenization with a leading zero adds the point at infinity to
        # the numerator. Only primes in the denominator's leading coefficient
        # can be introduced into the homogeneous resultant.
        primes=set(factorint(abs(int(resultant(num,den)))))|set(factorint(abs(D[0])))
        C=1
        for prime in primes:
            p=int(prime)
            live=[(False,0),(True,0)]
            q=1
            while live:
                nxt=[]
                for reverse,x in live:
                    for z in range(x,p*q,q):
                        if reverse and z%p:continue
                        if all(prior['value'](h[::-1] if reverse else h,z,p*q)==0 for h in (N,D)):
                            nxt.append((reverse,z))
                if not nxt:C*=q
                q*=p
                live=nxt
        new.append((N,D,C))
assert [r[2] for r in new]==[6400,262144,262144]*2
branches=prior['branch_forms']
for n in range(2,256):
    for m in range(1,n):
        if gcd(m,n)>1:continue
        p,q=sorted(homogeneous(b,m,n) for b in branches)
        for N,D,_ in new:
            a,b=homogeneous(N,m,n),homogeneous(D,m,n)
            if b<0:a,b=-a,-b
            if not b or a<=2*q*b:continue
            g=gcd(a,b);a//=g;b//=g
            assert q*(q-p)*b*b>=gcd(a,p)*a
all_rows+=new
def active(w,J):
    radius=prior['gap_coeffs']
    lower=[bounds(f,J,w)[0] for f in radius]
    gaps=[(64*prod(v for k,v in enumerate(lower) if k!=j),0 if j<0 else len(radius[j])-1)
          for j in range(-1,len(lower))]
    accepted=[]
    q=(J*J+w*w)**8
    for i,(N,D,C) in enumerate(all_rows):
        hi=bounds(N,J,w)[1];lo=bounds(D,J,w)[0];k=len(D)-1
        if hi<2*q*lo:continue
        if any(g*lo*lo*J**(k+16)*256**(k-d)>=C*hi*J**(15-d+2*k) for g,d in gaps):
            continue
        accepted.append(i)
    return accepted
def extra_pairs(w,J):
    return [(i,j) for i,j in combinations(active(w,J),2) if j>=33 and i//3!=j//3]
refined=0
for w in range(512):
    if not extra_pairs(w,512):continue
    for sub in range(w*64,(w+1)*64):
        assert not extra_pairs(sub,32768)
        refined+=1
print("All 39 translates checked; additional cross-label intervals ruled out:",refined,flush=True)
