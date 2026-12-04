"""Invert every locally surviving source point and test both lifts of the chord."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import sys
from weighted_completion_verify import rc,add,mul
here=Path(__file__).resolve().parent
ls=(here/'weighted_rank4_model.tsv').read_text().splitlines();d=int(ls[0]);p0,p1,p2,*K=[tuple(map(F,l.split())) for l in ls[1:]]
U=7*31*37*883*1063;c=U**2;beta=980317
G=[(F(75409),F(3695041)),(F(161148),F(61397388)),(F(904908),F(860567508)),(F(182994721,1024),F(2383732503503,32768))]
q=K[0];x,y=q
r,s=rc(y+4*d),rc(y-4*d);N=r*r+r*s+s*s;A=r+s;lam=F(3,2)*N*c/U**3
for l in (here/f'source_{sys.argv[1]}.survivors').read_text().splitlines():
    ns=list(map(int,l.split()));R=None
    for n,B in zip(ns,G):R=add(R,mul(B,n))
    if R is None or R[1]==3*A*lam:print(ns,'degenerate');continue
    assert R[1]**2==R[0]**3-432*beta*beta
    m=A+6*N/(R[1]/lam-3*A);disc=m**4-6*m*m*x-8*m*y-3*x*x
    if disc<0:continue
    h=F(isqrt(disc.numerator),isqrt(disc.denominator))
    if h*h!=disc:continue
    for j in set([h,-h]):
        u=(m*m-x+j)/2;v=y-m*(u-x);P=(u,v)
        assert v*v==u**3+16*d*d
        coset=rc((v+4*d)/(p0[1]+4*d)) is not None
        if not coset:print(ns,'second chord point outside pivot coset');continue
        z1=rc((add(P,K[0])[1]-v)/c);z2=rc((add(P,K[1])[1]-v)/c)
        print(ns,'original pivot',P==p0,'cube roots on both translated axes',z1,z2)
        if P!=p0 and z1 not in (0,None) and z2 not in (0,None):print('NEW SURVIVING PIVOT',P)
