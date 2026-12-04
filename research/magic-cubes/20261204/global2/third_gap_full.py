"""Full small-gap group recovery and all height-eligible third-column differences."""
from low_index_seeds import rows,points,height,root3_coordinates
from third_gap_specialize import data
from third_gap_descent import rational_descent,eisenstein_descent
from missing_corner import weierstrass,height_interval,add,signed_multiples
from missing_saturation import witnesses
from fractions import Fraction as F
from math import gcd,lcm,isqrt
from sympy import integer_nthroot,primerange

SEEDS=[(-8,a,a-1) for a in [24,25,27,30,31,32,34,35]]+[(9,5,2),(9,26,11)]

def check(k,a,b):
    n,m=(1,2) if k==-8 else (1,-3)
    grid=rows(a,b,k,n,m)
    assert grid
    r=grid[0][1]
    rr,scale,div,d,fs,(lo,hi)=data(a,b,k,n,m)
    dimension1=rational_descent(fs)[1]
    dimension2=eisenstein_descent(fs)[0]
    assert dimension1*dimension2==27
    aa,bb,cc,ee=(F(t,div) for t in rr)
    P=weierstrass(aa,-bb,d);Q=weierstrass(cc,-ee,d)
    A0,A1=height_interval(P,d);B0,B1=height_interval(Q,d);C0,C1=height_interval(add(P,Q),d)
    ip=max(abs(F(C0-A1-B1,2)),abs(F(C1-A0-B0,2)))
    lam=min(A0,B0)-ip
    assert lam>0
    # d/gcd(d,2) divides every reduced ordinate denominator. Lower height error <3 bits.
    minnorm=(d//gcd(d,2)).bit_length()-4
    indexcap=isqrt((4*A1*B1)//(3*minnorm**2))
    certs=[]
    for ell in primerange(2,indexcap+1):
        t=witnesses(ell,(F(d),P,Q));assert t is not None;certs.append((ell,t))
    pp=points(a,b,(k,n,m))
    normal=pp[k][1]*scale/div
    small=bb/normal
    big=aa/normal
    assert 1<small<big
    off=big**3-small**3
    B=big**3+small**3-2
    common=lcm(off.denominator,B.denominator)
    A,B,C=2*common,int(B*common),int(off*common)
    g=gcd(gcd(A,B),C)
    amp=max((A+abs(B))//g,abs(C)//g)
    qmax=3*height(r).bit_length()+amp.bit_length()+2
    normcap=int(qmax/lam)
    radius=isqrt(normcap)
    tab1=signed_multiples(P,radius);tab2=signed_multiples(Q,radius)
    tried=passed=0;wits=0
    for i in range(-radius,radius+1):
        for j in range(-radius,radius+1):
            if not 0<i*i+j*j<=normcap:continue
            T=add(tab1[i],tab2[j]);tried+=1
            if T is None:continue
            top,sgn=root3_coordinates(T,d)
            z=-sgn/normal
            if z<=0 or top/normal<=0:continue
            t=z**3-small**3+1
            if t<=0:continue
            y,ok=integer_nthroot(t.numerator,3)
            h,okh=integer_nthroot(t.denominator,3)
            if not ok or not okh:continue
            x=F(y,h)
            if x in (F(1),r):continue
            if x<=1:continue
            passed+=1
            ro=[v for pair in grid for v in pair]+[x,z,top/normal]
            if len(set(ro))==9:
                assert z**3-x**3==small**3-1
                assert (top/normal)**3-x**3==big**3-1
                print('NINE-ROOT WITNESS',k,a,b,i,j,ro,flush=True);wits+=1
    print('seed',k,a,b,'D',d,'descent cardinalities',dimension1,dimension2,'Gram eigenvalue lower',lam,'height lower',minnorm,'saturation cap',indexcap,'certificates',certs,'fourth max q',qmax,'m²+n² cap',normcap,'tested',tried,'new positive cube axes',passed,'full witnesses',wits,flush=True)

if __name__=='__main__':
    for seed in SEEDS:check(*seed)
