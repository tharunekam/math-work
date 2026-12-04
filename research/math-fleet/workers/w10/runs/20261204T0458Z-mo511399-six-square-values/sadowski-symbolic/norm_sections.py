"""Exact sections over Q(t,s), s^2=33t^2+46t+17; research, not a proof of MO511399."""
import json, math, sys, time
from pathlib import Path
import sympy as S
from sympy.polys.fields import field
from sympy.polys.domains import QQ

F, t = field('t', QQ)
D = 33*t*t+46*t+17

class K:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        self.a=F(a);self.b=F(b)
    @staticmethod
    def co(x):return x if isinstance(x,K) else K(x)
    def __add__(self,o):
        o=K.co(o);return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o):return self+-K.co(o)
    def __rsub__(self,o):return K.co(o)+-self
    def __mul__(self,o):
        o=K.co(o);return K(self.a*o.a+self.b*o.b*D,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def inv(self):
        n=self.a*self.a-self.b*self.b*D
        if not n:raise ZeroDivisionError
        return K(self.a/n,-self.b/n)
    def __truediv__(self,o):return self*K.co(o).inv()
    def __rtruediv__(self,o):return K.co(o)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        r=K(1);v=self
        while n:
            if n&1:r=r*v
            v=v*v;n//=2
        return r
    def __eq__(self,o):
        o=K.co(o);return self.a==o.a and self.b==o.b
    def __repr__(self):return f'({self.a})+({self.b})*s'
    def at(self,tt,ss):
        def ev(f):return f.numer.evaluate(t.numer,tt)/f.denom.evaluate(t.numer,tt)
        return ev(self.a)+ev(self.b)*ss

def sqrt_rat(f):
    e=f.as_expr();n,d=S.fraction(e)
    def sqrt_poly(p):
        co,fac=S.factor_list(p)
        r=S.sqrt(co)
        if not r.is_Rational or any(power%2 for _,power in fac):return None
        for z,power in fac:r*=z**(power//2)
        return r
    rn,rd=sqrt_poly(n),sqrt_poly(d)
    return None if rn is None or rd is None else F.from_expr(rn/rd)

def sqrt_k(z):
    if not z.b:
        r=sqrt_rat(z.a)
        if r is not None:return K(r)
        r=sqrt_rat(z.a/D)
        if r is not None:return K(0,r)
        raise ArithmeticError('no pure square')
    n=sqrt_rat(z.a*z.a-z.b*z.b*D)
    if n is None:raise ArithmeticError('norm not square')
    for nn in (n,-n):
        r=sqrt_rat((z.a+nn)/2)
        if r:
            y=K(r,z.b/(2*r))
            if y*y==z:return y
    raise ArithmeticError('square root not recovered')

b=12*t+7;c=12*t*t+19*t+8
lead=b*c;quad=b+c+b*c;linear=1+b+c
def cubic(x):return (x+1)*(b*x+1)*(c*x+1)
def point(x):
    x=K.co(x);y=sqrt_k(cubic(x));assert y*y==cubic(x);return x,y
def neg(p):return (p[0],-p[1]) if p else None
def plus(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;z,w=q
    if x==z:
        if y==-w:return None
        slope=(3*lead*x*x+2*quad*x+linear)/(2*y)
    else:slope=(w-y)/(z-x)
    u=(slope*slope-quad)/lead-x-z
    return u,slope*(x-u)-y
def scale(p,n):
    if n<0:return scale(neg(p),-n)
    r=None
    while n:
        if n&1:r=plus(r,p)
        p=plus(p,p);n//=2
    return r

def original_generators():
    return [point(0),point(4*t+1),point(K((21*t+13)/2,S.Rational(3,2)))]

def denominator_record(x):
    """Necessary condition Q(t) | A(t)^2-D(t)B(t)^2 for x=(A+B*s)/Q.

    A,B,Q have integer coefficients and s is an integer at each intended
    specialization. The condition follows by multiplying A+B*s by
    A-B*s. It is NOT claimed that norm(x) itself must be an integer:
    at the Pell specializations D(t) is already a rational square.
    Cancel the polynomial gcd of Q and this numerator before using a
    resultant. Denominator-zero specializations are separate exceptions.
    """
    aa,ad=S.fraction(x.a.as_expr());bb,bd=S.fraction(x.b.as_expr())
    A,B,Q=S.expand(aa*bd),S.expand(bb*ad),S.expand(ad*bd)
    var=S.Symbol('t');g=S.gcd(S.gcd(A,B),Q)
    A,B,Q=[S.cancel(z/g) for z in (A,B,Q)]
    coeffs=[v for z in (A,B,Q) for v in S.Poly(z,var,domain=QQ).all_coeffs()]
    clear=S.ilcm(*[v.q for v in coeffs]);A,B,Q=[S.expand(z*clear) for z in (A,B,Q)]
    original_Q=Q
    N,Q=S.fraction(S.cancel((A*A-D.as_expr()*B*B)/Q))
    Np,Qp=S.Poly(N,S.Symbol('t'),domain=QQ),S.Poly(Q,S.Symbol('t'),domain=QQ)
    lcm=S.ilcm(*[v.q for v in Np.all_coeffs()+Qp.all_coeffs()])
    N=S.expand(N*lcm);Q=S.expand(Q*lcm)
    content=S.igcd(*[int(v) for v in S.Poly(N,S.Symbol('t')).all_coeffs()+S.Poly(Q,S.Symbol('t')).all_coeffs()])
    N=S.expand(N/content);Q=S.expand(Q/content)
    record={'a':str(x.a),'b':str(x.b),'integer_A':str(S.factor(A)),
            'integer_B':str(S.factor(B)),'original_denominator':str(S.factor(original_Q)),
            'necessary_numerator':str(S.factor(N)),'necessary_denominator':str(S.factor(Q)),
            'necessary_denominator_degree':int(S.degree(Q,S.Symbol('t')))}
    if S.degree(Q,S.Symbol('t'))>0:
        R=S.resultant(N,Q,S.Symbol('t'));assert R!=0
        record['resultant']=str(R)
        factors=S.factorint(R,limit=100000)
        record['resultant_factors']={str(p):int(e) for p,e in factors.items()}
        record['resultant_fully_factored']=all(p==-1 or S.isprime(p) for p in factors)
    return record

if __name__=='__main__':
    out=Path(sys.argv[1]);out.parent.mkdir(parents=True,exist_ok=True)
    gens=original_generators();print('GENERATORS',*[repr(p) for p in gens],flush=True)
    tors=[None,(K(-1),K()),(K(-1/b),K()),(K(-1/c),K())]
    records=json.loads(out.read_text()) if out.exists() else {}
    for raw in sys.argv[2:]:
        v=tuple(map(int,raw.split(',')));assert len(v)==3
        p=None
        for g,n in zip(gens,v):p=plus(p,scale(g,n))
        if p is None:continue
        for j,T in enumerate(tors):
            z=plus(p,T)
            if z is None:continue
            key=raw+':'+str(j);r=denominator_record(z[0]);records[key]=r
            print(key,'degree',r['necessary_denominator_degree'],'resultant',r.get('resultant_factors'),flush=True)
            out.write_text(json.dumps(records,indent=2)+'\n')
