from fractions import Fraction as Q
from pathlib import Path
from math import gcd,isqrt,prod
from collections import Counter
import gzip,json

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/'published-j-origins'


def double_x(X,h,j,k):
    if X is None:return None
    f=X**3+h*X*X+j*X+k
    if f==0:return None
    return (X**4-2*j*X*X-8*k*X+j*j-4*h*k)/(4*f)


def translate(X,z,y,w):
    ez=-y*w
    if X is None:return Q(ez)
    if X==ez:return None
    return ez+Q((ez+y*z)*(ez+w*z),X-ez)


def plus(P,Q0,h,j):
    if P is None:return Q0
    if Q0 is None:return P
    x,y=P;u,v=Q0
    if x==u and y==-v:return None
    slope=(v-y)/(u-x) if x!=u else (3*x*x+2*h*x+j)/(2*y)
    X=slope*slope-h-x-u
    return X,slope*(x-X)-y


def run():
    count=Counter();hits=[]
    for l in gzip.open(PREV/'one-shared.tsv.gz','rt'):
        B,C,a,b,c,*_=map(int,l.split())
        abc=(a,b,c);d=a*b*c;t=a+b+c
        h=a*b+a*c+b*c;j=d*t;k=d*d
        X2=Q(t*t-4*h,4);X4=double_x(X2,h,j,k)
        R=(Q(0),Q(d));R2=plus(R,R,h,j);R4=plus(R2,R2,h,j)
        assert (R2[0] if R2 else None)==X2
        assert (R4[0] if R4 else None)==X4
        for z in (None,a,b,c):
            if z is None:
                if any(gcd(u,v)>1 for u,v in [(a,b),(a,c),(b,c)]):continue
                X=X4;P=R4;label='untranslated'
            else:
                v,w=[u for u in abc if u!=z]
                # Classification permits only slots with z coprime to both others.
                if gcd(z,v)!=1 or gcd(z,w)!=1:continue
                X=translate(X4,z,v,w)
                P=plus(R4,(Q(-v*w),Q(0)),h,j)
                label='translated'
            assert (P[0] if P else None)==X
            count[label]+=1
            if X is None:
                count[label+'_infinity']+=1
                continue
            mark=X/d
            if mark.denominator==1 and mark>0:
                n=int(mark);F=prod(1+e*n for e in abc);Y=isqrt(F);assert Y*Y==F
                hits.append(dict(abc=abc,z=z,mark=n,ordinate=Y))
    return dict(eligible_global_slots=count,hits=hits)
if __name__=='__main__':print(json.dumps(run(),indent=2))
