"""Eliminate the three free coefficients using the first two Laurent tails."""
from dataclasses import dataclass
import json
from flint import fmpq, fmpq_mpoly_ctx
from conic_log_jet import Quad, lift, log_jet, sqrt33, s1, s2

ctx = fmpq_mpoly_ctx.get(['l','m'])
l,m = ctx.gens()
N = l*l-33*m*m
D = N**2

@dataclass
class Algebra:
    a: object
    b: object

    def __add__(self,x):
        y=algebra(x)
        return Algebra(self.a+y.a,self.b+y.b)
    __radd__=__add__

    def __neg__(self):return Algebra(-self.a,-self.b)
    def __sub__(self,x):return self+-algebra(x)
    def __rsub__(self,x):return algebra(x)+(-self)
    def __mul__(self,x):
        y=algebra(x)
        return Algebra(self.a*y.a+33*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def __pow__(self,n):
        return algebra(1) if n==0 else self*self**(n-1)
    def __truediv__(self,x):return self*fmpq(1,x)


def algebra(x):
    if isinstance(x,Algebra):return x
    if isinstance(x,Quad):return Algebra(x.a,x.b)
    return Algebra(x,0)


s3=-s1*s2/sqrt33
def log_four(k,a1,a2,a3,q0):
    H0,H1,H2=log_jet(k,a1,a2,q0)
    p=a1/k
    h=a2/k
    q1=-q0*p/2
    q2=q0*(3*p**2/8-h/2)
    q3=q0*(-5*p**3/16+3*p*h/4-a3/(2*k))
    H3=(q3-(q0**2*q2+q0*q1**2)/2+(3*q0**4/8-q0**2/24)*q1
          -5*q0**7/112+q0**5/240-5*q0**3/864)
    return H0,H1,H2,H3


basis=[log_four(lift(1),lift(0),lift(0),lift(0),lift(1)),
       log_four(lift(4),lift(1),lift(0),lift(0),lift(1)/2),
       log_four((21+3*sqrt33)/2,(13+3*s1)/2,3*s2/2,3*s3/2,(sqrt33-3)/12)]
L=Algebra(l,m)
Lc=Algebra(l,-m)
slope=[basis[0][u]-2*basis[1][u] for u in range(4)]
assert slope[0].is_zero() and slope[1].is_zero() and not slope[2].is_zero()
assert all(not x.b for x in slope)
def base(u):
    return algebra(basis[1][u])*(2*l+6*m)+algebra(basis[2][u])*(12*m)
U=base(1)
V0=base(2)
W0=base(3)
iD=(3*U**2*Lc*N-2*V0*D+(-algebra(1)/36+L**2/15)*L**3*D+algebra(s2)*L**3*(2*l*m))*(1/(2*slope[2].a))
V=V0*D+algebra(iD.a)*slope[2].a
W=W0*D+algebra(iD.a)*slope[3].a
fixed=-algebra(5)/432+2*L*U/15-L**2/180-2*L**4/189
second=-4*U**3*D+6*U*V*L-2*W*L**2+L**5*(fixed*D+algebra(s3)*(2*l*m))
def strip(p):
    for f in (m,N):
        while (p%f).is_zero():p=p//f
    return p
P,Q,R = [strip(z) for z in (iD.b,second.a,second.b)]
def evaluate_poly(p,a,b):
    return sum((coef*a**e[0]*b**e[1] for e,coef in p.to_dict().items()),fmpq(0))
def verify():
    resultants=[]
    for var,variable,scale in [(0,m,144),(1,l,16)]:
        d=P.resultant(Q,var).gcd(P.resultant(R,var))
        model=variable**24*(scale*variable**2-1)**2
        assert d*model.leading_coefficient()==model*d.leading_coefficient()
        resultants.append(str(model))
    retained=[]
    for ii in (fmpq(-1,4),fmpq(0),fmpq(1,4)):
        for jj in (fmpq(-1,12),fmpq(1,12)):
            if any(evaluate_poly(v,ii,jj) for v in (P,Q,R)):
                continue
            I = evaluate_poly(iD.a,ii,jj)/evaluate_poly(D,ii,jj)
            J = 2*ii-2*I+6*jj
            K = 12*jj
            if all(x.q==1 for x in (I,J,K)):
                retained.append([int(I),int(J),int(K)])
    assert sorted(retained)==[[-1,1,-1],[0,0,-1],[0,0,1],[1,-1,1]]
    return dict(resultant_gcd_models=resultants,integer_words=sorted(retained))

if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
