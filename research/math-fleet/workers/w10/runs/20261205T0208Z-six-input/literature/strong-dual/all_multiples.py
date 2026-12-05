"""Explicit all-multiple certificate for the dual’s six designated rational inputs."""
from construct import *
from math import gcd, isqrt, ceil
import sympy as sp
u=sp.symbols('u')
def rat(x):return Q(int(x.p),int(x.q))
def size(x):return max(abs(x.numerator),x.denominator)
def common_gcd(xs):return Q(gcd(*(x.numerator for x in xs)),lcm(*(x.denominator for x in xs)))
def fixed_pole(alpha,beta,g,roots):
    labels=sp.symbols('z');z=labels
    f=sp.Poly((1-z)**3-u*z*(1-z)**2+alpha*z*z*(1-z)+beta*z**3,z)
    a,b,c,d=f.all_coeffs();K=sp.Poly(b*b-3*a*c-g*g*a*a,u)
    disc=sp.Poly(sp.discriminant(f.as_expr(),z),u)
    rr=sorted(sp.Rational(r+alpha/r+beta/r**2) for r in roots)
    assert len(set(rr))==3 and disc.degree()==3 and all(disc.eval(r)==0 for r in rr) and disc.LC()>0 and K.degree()==2 and K.LC()>0
    q=-K.all_coeffs()[1]/(2*K.LC());test=list(rr)
    if rr[0]<=q<=rr[1] or q>=rr[2]:test.append(q)
    assert min(K.eval(v) for v in test)>0
    return dict(discriminantRoots=list(map(str,rr)),widthCriticalPoint=str(q),positiveWidthRemainderAt=[str(v) for v in test],lowerRemainder=str(min(K.eval(v) for v in test)))
def duplication(roots):
    f0=-prod(roots);f1=sum(a*b for a,b in combinations(roots,2));f2=-sum(roots)
    f,g=u**4-2*f1*u*u-8*f0*u+f1*f1-4*f2*f0,4*(u**3+f2*u*u+f1*u+f0)
    F=sp.Poly(f,u,domain=sp.QQ);G=sp.Poly(g,u,domain=sp.QQ);den=lcm(*(int(v.q) for v in [*F.all_coeffs(),*G.all_coeffs()]));F*=den;G*=den
    cont=gcd(*(abs(int(v)) for v in [*F.all_coeffs(),*G.all_coeffs()]));F=F.exquo_ground(cont);G=G.exquo_ground(cont)
    reverse=lambda P:sp.Poly(sum(P.nth(i)*u**(4-i) for i in range(5)),u,domain=sp.QQ)
    m=1;c=Q(0)
    for a,b in [(F,G),(reverse(F),reverse(G))]:
        s,t,k=sp.gcdex(a,b);assert k.as_expr()==1
        v=list(s.all_coeffs())+list(t.all_coeffs());m=lcm(m,*(int(i.q) for i in v))
        c=max(c,sum(abs(rat(i)) for i in v))
    M=max(Q(1),c*m,sum(abs(rat(i)) for i in F.all_coeffs()),sum(abs(rat(i)) for i in G.all_coeffs()))
    return ceil(M).bit_length()
def run(t):
    a,b,c=A=source(t);D=prod(A);rs=ec(A);roots=[r-1 for r in rs];P=Q(-1),D;S=Q(0),root(value(roots,Q(0)))
    assert all(root(1+i*j) for i,j in combinations(A,2)) and mul(roots,S,3) is None and S[1] and S[1]**2==value(roots,Q(0))
    # A=2m with m the slope at u=0, B=2l.  Alpha=AB and beta=B^2.
    alpha=2*sum(r*s for r,s in combinations(roots,2));beta=4*S[1]**2
    tau=a*(1+b*c)/(1+a*(b+c-a));marks=list(map(Q,[0,a,b,c,-D,tau]));assert len(set(marks))==6 and root(tau/a)
    w=[-D/y-1 for y in marks[1:]];g=common_gcd([x/D for x in marks]);fq=fixed_pole(alpha,beta,g,roots)
    B=max(map(size,w));detprod=prod(abs(z.numerator*h.denominator-z.denominator*h.numerator) for z,h in combinations(w,2))
    Eg=(2*B)**4*lcm(*(z.denominator for z in w))*detprod
    h2=4*(1+abs(alpha)+2*abs(beta))*lcm(alpha.denominator,beta.denominator)
    Hbound=Eg*(isqrt(ceil(h2))+1)
    s=duplication(roots);e=(s+2)//3;k=0;Q0=P
    while size(Q0[0]).bit_length()-1<=e+10:
        k+=1;Q0=add(roots,Q0,Q0)
    m=size(Q0[0]).bit_length()-1-e
    # h_inf(P) >= m/4^k>0, also proves non-torsion.  Check every j up to the last possible odd index.
    n2=((Hbound.bit_length()+e)*4**k)//m
    lim=isqrt(n2);stats=Counter();review=[]
    for j in range(3,lim+1,2):
        T=mul(roots,P,j);orbit=[T,add(roots,T,S),add(roots,T,neg(S))];dual=[(V[0]+1)/D for V in orbit]
        if len(set(dual))<3 or not all(dual):continue
        assert all(root(prod(1+z*t for z in dual)) for t in marks)
        W,K=normalize(ec(dual),[t*prod(dual) for t in marks]);stats.update(W);stats['models']+=1;stats['hits']+=len(K)
        if W['real'] or K:review.append(dict(j=j,chambers=W,hits=K))
    return dict(t=str(t),abc=list(map(str,A)),marks=list(map(str,marks)),alpha=str(alpha),beta=str(beta),markGcd=str(g),fixedPole=fq,allPolesHeightBound=str(Hbound),duplicationLogError=s,canonicalErrorCeiling=e,doubleExponent=k,heightLowerNumerator=m,heightLowerDenominator=4**k,oddMultiplierMaximum=lim,finiteStats=dict(stats),survivingRealChambers=review)
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    for t in sys.argv[1:]:
        print(json.dumps(run(Q(t)),separators=(',',':')),flush=True)
