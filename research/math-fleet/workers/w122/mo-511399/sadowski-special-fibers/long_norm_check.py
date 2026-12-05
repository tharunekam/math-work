"""Enumerate long-period norm solutions with an independent modular equality filter."""
from itertools import product
from math import isqrt,prod
from flint import fmpz
from sympy import sqrt_mod
from pell_fibers import records,combine

def checked_records(D,k,factors,limit):
    h=isqrt(D)
    if h*h==D:
        yield from records(D,k,factors,limit);return
    vmax=((fmpz(limit)**2-k*k)//D).isqrt()
    choices=[]
    for p,e in factors.items():
        vals=[(1,[0])]
        for j in range(1,e+1):
            N=p**(2*j);rr=list(map(int,sqrt_mod(D,N,all_roots=True)))
            if rr:vals.append((N,rr))
        choices.append(vals)
    for selected in product(*choices):
        N=prod(x for x,s in selected);g=k//isqrt(N);bound=vmax//g;starts=[0];mod=1
        for m,rs in selected:
            starts=[combine(x,mod,r,m) for x in starts for r in rs];mod*=m
        for z in starts:
            assert (z*z-D)%N==0
            P,Q=-z,N
            # Track both convergents modulo an auxiliary prime. A nonzero norm
            # discrepancy excludes the candidate without any large multiplication.
            prime=65521 if N%65521 else 65519
            pm,pn,qm,qn=1,0,0,1
            A,B,C,H=map(fmpz,(1,0,0,1))
            while C<=bound:
                a,b,c,d=1,0,0,1
                for _ in range(384):
                    t=(P+h+(Q<0))//Q
                    a,b,c,d=t*a+b,a,t*c+d,c
                    pm,pn,qm,qn=(t*pm+pn)%prime,pm,(t*qm+qn)%prime,qm
                    P=t*Q-P;assert (D-P*P)%Q==0;Q=(D-P*P)//Q
                    if ((N*pm+z*qm)**2-D*qm*qm-N)%prime:continue
                    q=C*a+H*c
                    if q>bound:break
                    u=N*(A*a+B*c)+z*q
                    if 0<u and g*u<=limit and u*u-D*q*q==N:
                        yield int(g*u),int(g*q)
                A,B,C,H=A*a+B*c,A*b+B*d,C*a+H*c,C*b+H*d
