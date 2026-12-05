from fractions import Fraction
from input_sections import K,t,P,A,B,C,Q,R,T,add,neg
import sympy as S
import json
X=S.Symbol('t')
roots=[-X*(X-1)**2,-(X-1)**2,-X]
disc=S.factor(16*S.prod((a-b)**2 for i,a in enumerate(roots) for b in roots[i+1:]))
c4=S.factor(16*(sum(roots)**2-3*(roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2])))
def deg(p):return -99999 if not p else p.degree()
def mul(n,p):
    if n==0:return None
    q=mul(n//2,p);r=add(q,q)
    return r if n%2==0 else add(r,p)
assert add(P,P)==neg(R) and add(neg(P),T[3])==Q
u12=A*mul(12,P)[0]; dn,dd=deg(u12.numer),deg(u12.denom)
infty=max(0,dn-dd-4)
assert infty%2==0 and dd%2==0
meet=Fraction(dd+infty,2)
height=(4+2*meet)/144
def evalt(f,n):
    def ev(p):return sum(Fraction(int(c.numerator),int(c.denominator))*n**e for (e,),c in p.items())
    return ev(f.numer)/ev(f.denom)
for multiple in range(1,9):
    ui=A*mul(multiple,P)[0]
    short=evalt(9*ui+3*B,5)
    if short.denominator>1:break
polynomial=[]
for n in range(4):
    for index,tau in enumerate(T):
        pt=add(mul(n,P),tau)
        if pt is not None and (not pt[0] or pt[0].denom.degree()==0):
            polynomial.append(dict(n=n,torsion=index,x=str(pt[0])))
assert len(polynomial)==4
print(json.dumps(dict(polynomial_inputs=polynomial,roots=list(map(str,roots)),Delta=str(disc),c4=str(c4),components_order_exponent=12,multiple=12,numerator_degree=dn,denominator_degree=dd,pole_at_infinity_after_minimal_scaling=infty,intersection_O=int(meet),height=str(height),specialization=dict(t=5,n=multiple,short_X=str(short)),relations=['2P=-R','Q=-P+T3']),indent=2))
