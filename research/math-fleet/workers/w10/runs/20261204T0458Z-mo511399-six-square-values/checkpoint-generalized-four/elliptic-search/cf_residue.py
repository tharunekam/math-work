"""Bounded generalized Pell norms by modular square roots and convergents of a quadratic irrational."""
from math import isqrt
from sympy import divisors
from sympy.ntheory.residue_ntheory import sqrt_mod
from cf_pell import bounded
import sys,time

def residue_bounded(D,N,Umax):
    if D<1 or N<1:raise ValueError('positive D,N required')
    h=isqrt(D)
    if h*h==D:return bounded(D,N,Umax)
    if Umax*Umax<=N:return set()
    vmax=isqrt((Umax*Umax-N)//D)
    # The applications have square N. More generally gcd(U,V)² divides N.
    nroot=isqrt(N)
    if nroot*nroot==N:gs=list(map(int,divisors(nroot)))
    else:gs=[int(g) for g in divisors(N) if N%(int(g)**2)==0]
    pts=set()
    for g in gs:
        M=N//(g*g);vm=vmax//g
        if vm<1:continue
        zs=[0] if M==1 else sqrt_mod(D,M,all_roots=True)
        for z0 in zs:
            z=int(z0)
            # Rational p/q convergents of (sqrt(D)-z)/M, written (P+sqrtD)/Q.
            P=-z;Q=M; pprev,qprev=0,1; plast,qlast=1,0
            while True:
                a=(P+h+(Q<0))//Q
                p,q=a*plast+pprev,a*qlast+qprev
                if q>vm:break
                u=M*p+z*q
                if 0<u*g<=Umax and u*u-D*q*q==M:pts.add((g*u,g*q))
                P=a*Q-P
                assert (D-P*P)%Q==0
                Q=(D-P*P)//Q
                assert Q!=0
                pprev,qprev,plast,qlast=plast,qlast,p,q
    return pts

def test():
    n=0
    for D in range(1,199):
        for N in (1,2,3,4,5,6,8,9,13,15,16,24,25,36,49,64,81,100,144,225,400):
            umax=1200
            actual=residue_bounded(D,N,umax)
            expected={(isqrt(D*v*v+N),v) for v in range(1,1+isqrt((umax*umax-N)//D)) if isqrt(D*v*v+N)**2==D*v*v+N}
            assert actual==expected,(D,N,actual^expected)
            n+=1
    print('Exhaustive differential cases',n,'U<=1200')
if __name__=='__main__':test()
