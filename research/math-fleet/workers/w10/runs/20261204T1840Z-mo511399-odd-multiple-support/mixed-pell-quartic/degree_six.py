"""Recover and eliminate the only exceptional degree-six Padé vector."""
from math import isqrt
import json
import sympy as s


h,w,v=s.symbols('h w v')
n=8
S1=s.sqrt(1-h*h/(4*(h+27))).series(h,0,n).removeO()
S3=3*s.sqrt(1-h*h/(36*(h+27))).series(h,0,n).removeO()
basis=[(h+27)**i for i in range(5)]
rows=[[s.expand(series*col).coeff(h,j) for col in basis]
      for series in (S1,S3) for j in range(5,8)]
kernel=s.Matrix(rows).nullspace()
assert len(kernel)==1
Y=s.expand(sum(k*b for k,b in zip(kernel[0],basis))/kernel[0][-1])
def truncate(x, n):
    return sum(s.expand(x).coeff(h,k)*h**k for k in range(n))

Y1=truncate(S1*Y,n)
Y3=truncate(S3*Y,n)
assert s.degree(Y1,h)<=4 and s.degree(Y3,h)<=4
assert s.rem(S1*Y-Y1,h**n,h)==0 and s.rem(S3*Y-Y3,h**n,h)==0
X=s.factor((Y**2-h**8)/(4*(h+27)*h**6))
X=s.factor(X.subs(h,54/(w-1)))
target=16*(w*w-16)*(2*w*w-29)*(2*w*w-5)/243
assert s.factor(X-target)==0
t=(w*w-1)/27
F1,F2,F3=[s.factor(1+q*X) for q in ((t-1)/4,t,(9*t-1)/4)]
assert s.factor(F2-(8*w**4-136*w**2+209)**2/81**2)==0
Q=16*v**4-784*v**3+12228*v**2-68608*v+68893
R=-3888*(4832*v**3-130128*v**2+990888*v-1372625)
assert s.factor((Q**2+R).subs(v,w*w)-2187**2*F1*F3)==0
positivity={}
for k,f in [('Q',Q),('-R',-R),('2Q+R-1',2*Q+R-1)]:
    coeffs=s.Poly(f.subs(v,v+10**6),v).all_coeffs()
    assert min(coeffs)>0
    positivity[k]=list(map(int,coeffs))
low=[]
for w0 in range(2,1000):
    zz,rem=divmod(w0*w0-1,27)
    if not rem and isqrt(zz)**2==zz and isqrt(zz)%2:
        m=int((Q**2+R).subs(v,w0*w0))
        f=isqrt(m)
        assert f*f<m<(f+1)**2
        low.append([w0,isqrt(zz),m,f,m-f*f])
assert [r[0] for r in low]==[26]
print(json.dumps(dict(Y=str(Y),Y1=str(Y1),Y3=str(Y3),x=str(X),
                      factors=[str(F) for F in (F1,F2,F3)],
                      squareGap={"Q":str(Q),"R":str(R)},
                      shiftedPositive=positivity,smallFiber=low)))
