"""An 18-site metric with all triangle determinants square/3 over Q_3, not a K embedding."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json

def valuation(x):
    if not x:raise ValueError
    a,b=x.numerator,x.denominator;k=0
    while a%3==0:a//=3;k+=1
    while b%3==0:b//=3;k-=1
    return k
def modq(x,n):return (x.numerator*pow(x.denominator,-1,n))%n
def local_square(x):
    if not x:return True
    k=valuation(x)
    return k%2==0 and modq(x/F(3)**k,3)==1
def localroot(x,k):
    r=1;m=3
    while m<3**k:
        goal=modq(x,3*m)
        r=next(v for v in (r,r+m,r+2*m) if v*v%(3*m)==goal);m*=3
    return r
def resquare(x,lo,hi,k):
    t=valuation(x);u=x/F(3)**t;root=localroot(u,k);m=3**k;den=1
    while True:
        den*=2
        lower=lo*lo*den**2/F(3)**t;upper=hi*hi*den**2/F(3)**t
        a=isqrt(lower.numerator//lower.denominator)+1
        a+=(root*den-a)%m
        if a*a<upper:return F(3)**t*F(a,den)**2
def heron(a,b,c):return 2*(a*b+b*c+c*a)-a*a-b*b-c*c
def color(k):
    q=min(k%18,(-k)%18);return 1 if q==2 else q
def main():
    # e=9(1+4sqrt(-3))/7, norm81 and ζ=(1+sqrt(-3))/2.
    # At p=1, distances² to 0,e,eζ are 1,556/7,673/7.
    B,C=F(556,7),F(673,7);template={1:F(1),3:F(3),4:B,5:B,6:F(81),7:C,8:C,9:F(3)}
    T=sorted({tuple(sorted([color(y),color(z),color(y-z)])) for y,z in combinations(range(1,18),2)})
    H=[heron(*(template[i] for i in tr)) for tr in T]
    assert all(h and local_square(h/3) for h in H)
    prec=max(valuation(h) for h in H)+1
    out={i:resquare(v,1+F(j,18),1+F(j+1,18),prec) for j,(i,v) in enumerate(template.items())}
    assert len(set(out.values()))==8 and all(1<v<4 for v in out.values())
    for tr in T:
        h=heron(*(out[i] for i in tr))
        assert h>0 and local_square(h/3)
    global_failure=next(tr for tr in T if not is_rational_square(heron(*(out[i] for i in tr))/3))
    print(json.dumps({'N':18,'depths':{i:valuation(v) for i,v in out.items()},'precision_exponent':prec,
        'squared_labels':{i:str(v) for i,v in out.items()},'triangle_types':len(T),'all_H_over_three_Q3_squares':True,
        'first_nonsquare_over_Q':global_failure},sort_keys=True))
def is_rational_square(x):return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
if __name__=='__main__':main()
