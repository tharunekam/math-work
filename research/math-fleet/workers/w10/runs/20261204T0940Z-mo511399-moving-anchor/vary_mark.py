"""Constructive deformation of (8,89),(4,17) with a=1. Replace 17 by
 t=18m^2-1; coprime chord denominators and the root-a discriminant enforce
 a generalized Pell equation. Search m<=250 and 1<=u<=5000 exactly.
"""
import json, math
from fractions import Fraction as Q
from pathlib import Path
from math import gcd,isqrt,prod

def square(n):return n>=0 and isqrt(n)**2==n

def candidates(mmax=250,umax=5000):
    norm_count=0;root_condition=0;integral_coeffs=0;split=[];by_m=[]
    for m in range(1,mmax+1):
        j=3*m;t=2*j*j-1;S1,S2=97,4+t;P1,P2=712,4*t
        g=gcd(S1-S2,P1-P2);n=(S1-S2)//g;p=(P1-P2)//g
        assert gcd(81,t-4)==1
        D=4*P1*P2;N=4*g*g;local=0
        for u in range(1,umax+1):
            zz=D*u*u+N;Z=isqrt(zz)
            if Z*Z!=zz:continue
            norm_count+=1;local+=1
            for z in (Z,-Z):
                Wn=z+(P1+P2)*u
                if Wn%g:continue
                W=Wn//g
                if W==0:continue
                for sign in (1,-1):
                    Vn=10*(j+sign*9)**2*u-W*g
                    if Vn%g:continue
                    V=Vn//g
                    if V<=0 or (n*u+V)%2 or (p*u+W)%2 or u*V%g:continue
                    root_condition+=1
                    d1,d2=(n*u+V)//2,(n*u-V)//2
                    e1,e2=(-p*u-W)//2,(-p*u+W)//2
                    h=Q(W,V);C=u*V//g
                    B=Q(d1*d1)-C*(S1+h)
                    A=2*d1*e1+C*(P1+S1*h)
                    if A.denominator!=1 or B.denominator!=1:continue
                    A,B=int(A),int(B);integral_coeffs+=1
                    assert A==2*d2*e2+C*(P2+S2*h) and B==d2*d2-C*(S2+h)
                    assert e1*e1-C*h*P1==1==e2*e2-C*h*P2
                    assert B==A-1+C
                    S=A-1;dis=S*S-4*C
                    if not square(dis):continue
                    R=isqrt(dis)
                    if (S-R)%2:continue
                    b,c=(S-R)//2,(S+R)//2
                    if not 1<b<c:continue
                    x=[4,8,t,89];a=[1,b,c];ys=[prod(1+v*w for v in a)for w in x]
                    assert all(square(y)for y in ys)
                    k=e1+d1*h;assert k==e2+d2*h
                    split.append(dict(m=m,t=t,u=u,Z=z,V=V,W=W,h=str(h),k=str(k),slopes=a,marks=x,ordinates=list(map(isqrt,ys)),line_slopes=[d1,d2],line_intercepts=[e1,e2]))
        if local:by_m.append([m,local])
    return dict(mmax=mmax,umax=umax,norm_solutions=norm_count,root_condition=root_condition,integral_coeffs=integral_coeffs,norm_by_m=by_m,split=split)

def complements(row):
    a=row['slopes'];A=sum(a);B=a[0]*a[1]+a[0]*a[2]+a[1]*a[2];C=prod(a);h,k=Q(row['h']),Q(row['k']);Fp=A+2*B*h+3*C*h*h
    N=1
    while not(N>=2*abs(h)+2 and C*N*N>=8*abs(Fp) and C*N>=B and C*N**3>1024*k*k):N*=2
    if N>2000000:return dict(bound=N,completed=False)
    out=set()
    for t in range(1,N):
        y2=prod(1+b*t for b in a)
        if not square(y2):continue
        for y in (isqrt(y2),-isqrt(y2)):
            if t==h:
                if y!=k:continue
                d=Fp/(2*k)
            else:d=(y-k)/(t-h)
            u=d*d/C-B/Q(C)-h-t
            if u.denominator==1 and u>0 and u!=t:
                u=int(u);assert square(prod(1+b*u for b in a));out.add(tuple(sorted((t,u))))
    pairs=sorted(out);marks=sorted({x for p in pairs for x in p})
    # A positive six distinct candidate needs no shared anchor restriction;
    # union of pairs already supplies all square marks.
    return dict(bound=N,completed=True,pairs=pairs,marks=marks,at_least_six=len(marks)>=6)

if __name__=='__main__':
    r=candidates()
    for x in r['split']:x['complements']=complements(x)
    Path(__file__).with_name('vary-mark-results.json').write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r,indent=2))
