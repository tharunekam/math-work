from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt
import json

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return c

def prod_linear(constants):
    p=[1]
    for t in constants: p=mul(p,[t,1])
    return p

counts={'polynomial_identity':0,'series':0,'pell':0,'gcd':0,'quadratic_wronskians':0,'nonproportional_even_pairs':0}
for k in range(5,61):
    J=list(range(1-k,k,2)); C=k*k-1; c=Q(C,3)
    F=prod_linear(J); H=prod_linear([C-3*j*j for j in J])
    composed=[0]*(2*k+1)
    for i,h in enumerate(H):
        for j in range(i+1): composed[2*j]+=h*comb(i,j)*3**j*(-C)**(i-j)
    assert composed==[3**k*v for v in mul(F,F)]
    assert F[k-2]==-k*c/2 and H[k-1]==0
    counts['polynomial_identity']+=1
    S=sum((c-j*j)**2 for j in J)
    for a in [Q(4,3),Q(3,2),Q(5,3),Q(2)]:
        u=Q(F[k-2],k)*(a-1/a)
        v=(F[k-4]*(a**k-a**(k-4))-comb(k,2)*a**(k-2)*u*u-F[k-2]*(k-2)*a**(k-3)*u)/(k*a**(k-1))
        beta=a*a
        assert 2*a*u-c+c*beta==0
        assert u*u+2*a*v==S/(2*k)*(1/beta-beta)!=0
        counts['series']+=1
    # At arbitrary points (not assumed collisions), the following exact
    # congruence is the resultant-based bound with the residual retained.
    for x in range(k,k+6):
        for y in range(x+2*k,x+2*k+6):
            U=3*x*x-C; V=3*y*y-C; G=gcd(U,V)
            fx=1; fy=1
            for j in J: fx*=x+j; fy*=y+j
            for a,b in [(1,2),(3,4),(5,6)]:
                residual=3**k*(a*a*fy*fy-b*b*fx*fx)
                assert (residual-(a*a-b*b)*H[0])%G==0
                counts['gcd']+=1
for k in range(2,10001):
    C=k*k-1; t=isqrt(C//3)
    pell=(3*t*t==C)
    member=(C%3==0 and t*t==C//3 and t<=k-1 and (t+k)%2==1)
    assert pell==member
    counts['pell']+=1
for A in product(range(-2,3),repeat=3):
    for B in product(range(-2,3),repeat=3):
        W=[A[1]*B[0]-A[0]*B[1],2*(A[2]*B[0]-A[0]*B[2]),A[2]*B[1]-A[1]*B[2]]
        # Independently convolve derivatives.
        L=mul([A[1],2*A[2]],B); R=mul(A,[B[1],2*B[2]])
        assert [l-r for l,r in zip(L,R)]==W+[0]
        if W[0]==W[2]==0 and W[1]!=0:
            assert A[1]==B[1]==0
            for c in (Q(4),Q(35,3),Q(21)):
                a=-c*(A[0]+A[2]); b=-c*(B[0]+B[2])
                # c(1-t^2)W+2t(aB-bA) == 0
                v=mul([c,0,-c],W)
                s=[0]+[2*(a*bb-b*aa) for aa,bb in zip(A,B)]+[0]
                assert [p+q for p,q in zip(v,s)]==[0]*5
                counts['nonproportional_even_pairs']+=1
        counts['quadratic_wronskians']+=1
print(json.dumps(counts,sort_keys=True))
