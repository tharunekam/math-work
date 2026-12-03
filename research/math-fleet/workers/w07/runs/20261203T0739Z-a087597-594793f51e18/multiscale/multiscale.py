"""Search for a full cubic square using closed leading and trailing decimal disturbances."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from endpoints import differences,adic_endpoint,root

DIGIT={1:5,2:2,4:8}


def leading(a,b,sign):
    s=DIGIT[a]
    i,r=divmod(s+a*b,9)
    if not r and sign<0:i,r=i-1,9
    width=len(str(abs(i)))+3
    prefix=s*(10**width-1)//9+i
    ten_v=10*differences(prefix)+abs(prefix%10-r)
    v=isqrt(ten_v//5)
    return (v if 5*v*v==ten_v else None),ten_v


def heads(limit):
    return [(a,b,sign,v) for a in DIGIT for b in range(-limit,limit+1) if b
            for sign in (-1,1) for v,_ in [leading(a,b,sign)] if v]


def tails(limit):
    return [(e,int(s)) for e in range(-limit,limit+1) for s in [root(1+8*adic_endpoint(e,3))] if s is not None]


def n_value(a,b,d,e,z):
    n,rem=divmod(a*z**4+b*z*z+d*z+e,3)
    assert rem==0
    return n


def polynomial(a,b,d,e):
    # B dominates all signed numerator coefficients, leaving at least four identical interior digits.
    h=max(abs(a),abs(b),abs(d),abs(e),3)
    width=max(10,2*len(str(h))+7)
    B=10**width
    n=n_value(a,b,d,e,B)
    dd=100*differences(n*(n+1)//2)
    out=[]
    while dd:
        dd,r=divmod(dd,B)
        out.append(r)
    return out, width


def full_square(p):
    coeff=[2*x for x in p]
    coeff[0]+=25
    if len(coeff)!=7:return None
    y3=isqrt(coeff[6])
    if y3*y3!=coeff[6] or y3==0:return None
    y2,r=divmod(coeff[5],2*y3)
    if r:return None
    y1,r=divmod(coeff[4]-y2*y2,2*y3)
    if r:return None
    y0,r=divmod(coeff[3]-2*y2*y1,2*y3)
    if r:return None
    y=[y0,y1,y2,y3]
    if coeff!=[sum(y[i]*y[j] for i in range(4) for j in range(4) if i+j==k) for k in range(7)]:
        return None
    return y


def identity(p,z):
    return sum(t*z**j for j,t in enumerate(p))


def self_test():
    for a,b,d,e in [(1,1,1,0),(2,4,-5,2),(4,-8,5,2),(1,25,21,-2),(4,11,-12,-3),(1,-22,3,0)]:
        p,w=polynomial(a,b,d,e)
        for ww in (w,w+1,w+3):
            z=10**ww
            n=n_value(a,b,d,e,z)
            assert 100*differences(n*(n+1)//2)==identity(p,z)
        assert (p+[0]*7)[6]==10*leading(a,b,1 if d>0 else -1)[1],(a,b,d,e,p,leading(a,b,1 if d>0 else -1))
        assert p[0]==100*adic_endpoint(e,3),(a,b,d,e,p)
    assert full_square([0, 0, 0, 10, 0, 0, 2])==[5,0,0,2]


if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--bmax',type=int,default=10000)
    pa.add_argument('--emax',type=int,default=10000)
    pa.add_argument('--dmax',type=int,default=0)
    pa.add_argument('--out',required=True)
    arg=pa.parse_args()
    self_test()
    h=heads(arg.bmax)
    t=tails(arg.emax)
    print('heads',len(h),h[:30],'tails',len(t),t[:25],flush=True)
    count=0
    winners=[]
    for a,b,sg,v in h:
        for e,base in t:
            for abs_d in range(1,arg.dmax+1):
                d=abs_d*sg
                if (a+b+d+e)%3:continue
                p,w=polynomial(a,b,d,e)
                y=full_square(p)
                count+=1
                if y:
                    result=dict(a=a,b=b,d=d,e=e,p=p,y=y,width=w)
                    print('CANDIDATE',result,flush=True)
                    winners.append(result)
    Path(arg.out).write_text(json.dumps(dict(heads=h,tails=t,bound=vars(arg),n=count,winners=winners)))
    print('examined',count,'winners',len(winners),flush=True)
