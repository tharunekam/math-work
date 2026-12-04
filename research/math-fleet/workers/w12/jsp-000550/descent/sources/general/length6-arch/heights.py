"""Exact duplication/Bezout bounds, rank-three height matrices and signed traces."""
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd
from sympy import Matrix, eye
import json
from pathlib import Path

CASES = [
    (1,2,[(10,6),(1,-21),(4,18)]),
    (2,5,[(50,90),(1010,30810),(266,-3654)]),
    (1,5,[(9,92),(21,64),(-5,-90)]),
    (1,10,[(-10,-330),(41,279),(70,-330)]),
]
def exp_gt(k,B):
    return sum((F(k**i,factorial(i)) for i in range(150)),F())>B
L2=2*sum((F(1,(2*i+1)*3**(2*i+1)) for i in range(20)),F())
U2=L2+F(9,4*41*3**41)

def compute(a,b,inputs):
    u,v,w=-8*a*b,5*a*a*b*b,a*a*b*b*(9*b*b+32*a*b+9*a*a)
    def add(A,B):
        if A is None: return B
        if B is None: return A
        x,y=A;t,z=B
        if x==t and y+z==0:return None
        k=(3*x*x+2*u*x+v)/(2*y) if A==B else (z-y)/(t-x)
        X=k*k-u-x-t
        return (X,k*(x-X)-y)
    def mult(A,n):
        if n<0:return mult((A[0],-A[1]),-n)
        R=None
        while n:
            if n&1:R=add(R,A)
            A=add(A,A);n//=2
        return R
    inputs=[tuple(map(F,x)) for x in inputs]
    for x,y in inputs: assert y*y==x**3+u*x*x+v*x+w
    b4,b6,b8=2*v,4*w,4*u*w-v*v
    f=[-b8,-2*b6,-b4,0,1]
    g=[b6,2*b4,4*u,4,0]
    cubic=lambda x: x**3+u*x*x+v*x+w
    for x,y in inputs:
        d=F(sum(f[i]*x**i for i in range(5)),sum(g[i]*x**i for i in range(5)))
        assert add((x,y),(x,y))[0]==d
    cm=max(sum(map(abs,f)),sum(map(abs,g)))
    N=Matrix(8,8,lambda i,j:(f if j<4 else g)[i-j%4] if 0<=i-j%4<=4 else 0)
    W=N.inv()[:,[0,7]]
    den=int(N.det())
    V=W*den
    assert all(v.is_Integer for v in V)
    assert N*V==eye(8)[:,[0,7]]*den
    cb=max(sum(abs(int(v)) for v in V[:,i]) for i in range(2))
    upper=next(z for z in range(1,100) if exp_gt(3*z,cm))
    lower=next(z for z in range(1,200) if 3**(3*z)>cb and exp_gt(3*z,cb))
    def dup(x,z):
        A=sum(c*x**i*z**(4-i) for i,c in enumerate(f))
        B=sum(c*x**i*z**(4-i) for i,c in enumerate(g))
        d=gcd(A,B)
        return A//d,B//d
    bits={}; H={}
    for i,j in [(i,j) for i in range(3) for j in range(i,3)]:
        p=inputs[i] if i==j else add(inputs[i],inputs[j])
        x=p[0].numerator; z=p[0].denominator
        for _ in range(6):x,z=dup(x,z)
        bits[i,j]=max(abs(x),abs(z)).bit_length()-1
        h=bits[i,j]
        H[i,j]=((h*L2-lower)/4096,((h+1)*U2+upper)/4096)
    G={}
    for i,j in H:
        G[i,j]=G[j,i]=H[i,i] if i==j else ((H[i,j][0]-H[i,i][1]-H[j,j][1])/2,(H[i,j][1]-H[i,i][0]-H[j,j][0])/2)
    M=Matrix(3,3,lambda i,j:sum(G[i,j])/2)
    epsilon=max(sum((G[i,j][1]-G[i,j][0])/2 for j in range(3)) for i in range(3))
    for bound in [F(1,2),F(1,4),F(1,8),F(1,16),F(1,32),F(1,64)]:
        N=M-(epsilon+bound)*eye(3)
        if all(N[:k,:k].det()>0 for k in [1,2,3]):break
    else:raise ArithmeticError("least eigenvalue")
    # Integral cubic generator beta=a*r^(1/3), |beta| < 3. U(P_alpha)=4ab−2b beta+3 beta².
    assert a*a*b<27
    pole_naive=4*a*b+6*b+27
    pole=next(z for z in range(1,200) if z%4==0 and z//4>upper and exp_gt(z//4-upper,pole_naive))
    control=next(z for z in range(1,150) if all(4*H[i,i][1]<z for i in range(3)))
    r=F(b,a)
    Bx=F(9,4)+8*r
    B=(a*a*Bx,a**3*(-3*Bx/2-3*r*r))
    x=(2*r*(2*(r*r-r)+r)+3*r*r)/(r*r)
    y=((x*x-4*r*r)*r-3*r*x-6*r**3)/(2*r)
    Tr=add(mult(B,2),(a*a*x,-a**3*y))
    lim=20
    points=[[mult(p,n) for n in range(-lim,lim+1)] for p in inputs]
    look={z:k-lim for k,z in enumerate(points[2])}
    hits=[]
    for i,A in enumerate(points[0]):
        for j,Bj in enumerate(points[1]):
            Z=add(A,Bj)
            C=add(Tr,None if Z is None else (Z[0],-Z[1]))
            if C in look:hits.append([i-lim,j-lim,look[C]])
    assert len(hits)==1
    return dict(a=a,b=b,basis=[[str(x),str(y)] for x,y in inputs],trace=list(map(str,Tr)),trace_coordinates=hits[0],one_norm=cm,bezout_norm=cb,upper=upper,lower=lower,bits64=[bits[i,j] for i,j in H],gram_lower=str(bound),twice_controls_height_lt=control,twice_pole_height_lt=pole,finite_point_height=['2logX+log1200',upper])

if __name__=='__main__':print(json.dumps([compute(*v) for v in CASES],indent=2))
