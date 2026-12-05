#!/usr/bin/env python3
"""Independent exact audit of the prime-power search: SymPy factorization,
NumPy modular tests and Python unbounded integer arithmetic on survivors."""
import json,math,sys
from pathlib import Path
import numpy as np
from sympy import factorint,primerange
from audit import readstrips,bounded_divisors
Q0=2048;QMAX=125000
powers=[]
for p in primerange(2,QMAX+1):
    if p%3!=1:continue
    q=p
    while q<=QMAX:
        if q>Q0:powers.append((q,p))
        q*=p
powers.sort();assert len({q for q,p in powers})==len(powers)
qs=np.array([q for q,p in powers],dtype=np.int64);ps=np.array([p for q,p in powers],dtype=np.int64);q3=qs**3
mods=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101)
R={p:np.array([i in {j*j%p for j in range(p)} for i in range(p)]) for p in mods}
QRES={p:q3%p for p in mods}
strips=readstrips(Path(sys.argv[1]));primary=json.loads(Path(sys.argv[2]).read_text())
c={'strips':len(strips),'Q0':Q0,'Qmax':QMAX,'split_prime_powers':len(qs),'bounded_divisors':0,'q_h_pairs':0,'coprime_pairs':0,'modular_survivors':0,'square_hits':0,'positive_pairs':0}
for a,b,d,e,f,g in strips:
    D=d**3-a**3;E=f**3-a**3
    lim=9*E//(Q0+1)**3
    if not lim:continue
    for h in bounded_divisors(factorint(D),lim):
        c['bounded_divisors']+=1
        stop=int(np.searchsorted(q3,9*E//h,side='right'));c['q_h_pairs']+=stop
        idx=np.flatnonzero(h%ps[:stop]!=0);c['coprime_pairs']+=len(idx)
        # q is 1 mod 3. Use x(x+h)=(D*q^3/h-h^2)/3.
        if (D//h-h*h)%3:continue
        for p in mods:
            if not len(idx):break
            delta=((4*(D//h%p)*QRES[p][idx]-h*h%p)*pow(3,-1,p))%p
            idx=idx[R[p][delta]]
        c['modular_survivors']+=len(idx)
        for j in idx:
            q=int(qs[j]);u=(D//h*q**3-h*h)//3
            if u<=0:continue
            delta=h*h+4*u;r=math.isqrt(delta)
            if r*r!=delta:continue
            c['square_hits']+=1
            if r>h and (r-h)%2==0:c['positive_pairs']+=1
for k in ('strips','Q0','Qmax','split_prime_powers','bounded_divisors','q_h_pairs','coprime_pairs','square_hits','positive_pairs'):
    assert c[k]==primary[k],(k,c[k],primary[k])
c['complete']=True
print(json.dumps(c,indent=2))
