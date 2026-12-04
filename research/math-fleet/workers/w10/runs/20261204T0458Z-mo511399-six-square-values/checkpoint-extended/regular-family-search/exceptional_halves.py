"""One exact two-division step on the exceptional Dujella seed groups."""
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'elliptic-search'))
from pell_ec import Curve
from saturate import all_halves

for line in open(sys.argv[1]):
    tok=line.split();family,k=tok[:2]
    a,b,c,rad,n=map(int,tok[2:7]);known=list(map(int,tok[7:7+n]))
    gen=list(map(F,tok[8+n:])); cv=Curve(a,b,c)
    es=list(map(F,(-a*b,-a*c,-b*c)))
    seeds=[]
    for x in gen:
        v=(a*x+1)*(b*x+1)*(c*x+1)
        y=F(isqrt(v.numerator),isqrt(v.denominator));assert y*y==v
        seeds.append((cv.d*x,cv.d*y))
    tors=[(e,F(0)) for e in es[:2]]; old=list(gen)
    for mask in range(1,1<<(len(seeds)+2)):
        P=None
        for i,p in enumerate(seeds+tors):
            if mask>>i&1:P=cv.add(P,p)
        if not P:continue
        h=all_halves(P,es,cv)
        if not h:continue
        x=h[0][0]/cv.d
        if x not in gen:
            gen.append(x)
    print(family,k,a,b,c,rad,n,*known,len(gen),*gen)
