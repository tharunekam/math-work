"""Q(v) shell and global integrality via regularization at v²=33, independently of resultants."""
import gzip,hashlib,json,math,sys,time
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sympy as S
from sympy.polys.fields import field
from sympy.polys.domains import QQ
F,v=field('v',QQ)
p=Path(__file__).resolve().parent
h=v*v-33
t=(4*v*v-54*v+178)/h
s=(-27*v*v+310*v-891)/h
b=12*t+7;c=12*t*t+19*t+8;L=b*c
A2=b+c+L;A1=L*(1+b+c);roots=(-L,-c,-b)
G=((0*L,L), (L*(4*t+1),L*(96*t**3+152*t*t+76*t+12)),
   (L*(21*t+13+3*s)/2,L*(972*t**3+2043*t*t+1458*t+351+(180*t*t+249*t+87)*s)/2))
for X,Y in G:assert Y*Y==math.prod(X-r for r in roots)
def add(P,Q_):
    if P is None:return Q_
    if Q_ is None:return P
    x,y=P;u,w=Q_
    if x==u:
        if y==-w:return None
        m=(3*x*x+2*A2*x+A1)/(2*y)
    else:m=(w-y)/(u-x)
    z=m*m-A2-x-u
    return z,m*(x-z)-y
@cache
def mult(i,k):
    if k<0:
        a,b=mult(i,-k);return a,-b
    if k==0:return None
    if k==1:return G[i]
    if k%2==0:return add(mult(i,k//2),mult(i,k//2))
    return add(mult(i,k-1),G[i])
def as_poly(f):
    return S.Poly.from_dict({m:S.Rational(a.numerator,a.denominator) for m,a in f.items()},vv,domain='QQ')
vv=S.symbols('v');H=S.Poly(vv**2-33,vv,domain='QQ')
def rational(f):
    n,d=as_poly(f.numer),as_poly(f.denom)
    z=S.ilcm(*(c.q for c in n.all_coeffs()+d.all_coeffs())) if n.degree()+d.degree()>0 else S.ilcm(n.LC().q,d.LC().q)
    an=[int(c*z) for c in n.all_coeffs()];ad=[int(c*z) for c in d.all_coeffs()]
    g=math.gcd(*an,*ad)*(1 if ad[0]>0 else -1)
    return [a//g for a in an],[a//g for a in ad]
def elem(P):return F.from_expr(P.as_expr())
def modh(n,d):return (n*d.invert(H)).rem(H)
def vnorm(a):return sum(abs(c)*8**i for (i,),c in a.terms())
def qstr(x):return str(x)
def integral_tail(f):
    # Subtract exactly the principal parts at both conjugate poles over infinity.
    reg=f;terms=[];U=as_poly(t.numer);V=as_poly(s.numer)
    while True:
        n,d=as_poly(reg.numer),as_poly(reg.denom)
        if d.rem(H):break
        j=0
        while not d.rem(H):d=d.exquo(H);j+=1
        # The h^j principal numerator at the two infinite points.
        lead=modh(n,d); basisU=(U**j).rem(H);basisV=(V*U**(j-1)).rem(H)
        a,b=S.Matrix([[basisU.nth(0),basisV.nth(0)],[basisU.nth(1),basisV.nth(1)]]).inv()*S.Matrix([lead.nth(0),lead.nth(1)])
        terms.append((j,a,b));reg-=F(a)*t**j+F(b)*s*t**(j-1)
    den=math.lcm(*(int(v.q) for j,a,b in terms for v in (a,b))) if terms else 1
    w=den*reg
    n,d=as_poly(w.numer),as_poly(w.denom)
    z=modh(n,d); al,be=z.nth(0),z.nth(1)
    # For an integral fiber, w belongs to Z. Thus g(w) belongs to Z.
    if be:
        g=[S.Integer(1),-2*al,al*al-33*be*be]; degree=2
    else:g=[S.Integer(1),-al];degree=1
    k=math.lcm(*(int(c.q) for c in g));g=[int(k*c) for c in g]
    exp=sum((n**(degree-i)*d**i)*c for i,c in enumerate(g))
    if exp.is_zero:
        return dict(terms=[[j,qstr(a),qstr(b)] for j,a,b in terms],H=den,limit=[qstr(al),qstr(be)],equation=g,regular_identity=True),None,[]
    rem=exp.exquo(H)
    inv=d.invert(H);diff=(d*inv-S.Poly(1,vv,domain='QQ')).exquo(H)
    B=math.ceil(max(60,4+1484*vnorm(diff),4+742*vnorm(rem)*(2*vnorm(inv))**degree))
    # Equality g(w)=0 can occur only for rational v roots of rem, apart from the two irrational roots of H.
    zero=[]
    if not be:
        # Avoid factorization: all roots of rem have |v| integer-height bounded via the
        # exact same Bezout inequality after all copies of H are removed.
        r=rem;power=1
        while not r.rem(H):r=r.exquo(H);power+=1
        iv=r.invert(H);ef=(r*iv-S.Poly(1,vv,domain='QQ')).exquo(H)
        B=max(B,math.ceil(4+1484*vnorm(ef)))
    return dict(terms=[[j,qstr(a),qstr(b)] for j,a,b in terms],H=den,limit=[qstr(al),qstr(be)],equation=g,regular_identity=False,bound=str(B)),B,zero

def pell(B):
    o={}
    for y,k in [(1,1),(10,2),(34,6),(109,19)]:
        while y<=33*B+23:
            if y>23 and (y-23)%33==0:o[(y-23)//33]=k
            y,k=23*y+132*k,4*y+23*k
    return sorted(o.items())
def hv(a,m,n,D):
    aa=[0]*(D+1-len(a))+a
    val=aa[0];nn=n
    for c in aa[1:]:val=val*m+c*nn;nn*=n
    return val
def slope(t,s):
    if t==4:return (155,27) if s==27 else (1,0)
    v=Q(s-27,t-4);return v.numerator,v.denominator
def known(t,s):
    return {t,4*t+1,(21*t+13+3*s)//2,(21*t+13-3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}
def program(indices):
    vecs=sorted((m,n,k) for k in range(1,6) for m in range(-4,5) for n in range(-4,5) if abs(m)+abs(n)+k==5)
    assert len(vecs)==41
    for id in indices:
        m,n,k=vecs[id]
        X,Y=add(add(mult(0,m),mult(1,n)),mult(2,k))
        for j in range(4):
            file=p/'charts'/f'{id:02}-{j}.json.gz'
            if file.exists():continue
            z=X
            if j:
                e=roots[j-1];a,b=[h for h in roots if h!=e]
                z=e+(e-a)*(e-b)/(X-e)
            f=z/L;N,D=rational(f)
            cert,B,_=integral_tail(f)
            out=dict(vector=[m,n,k,j],num=N,den=D,tail=cert,poles=[],integral=[])
            if B is not None:
                ds=pell(B);out['pell_checks']=2*len(ds)
                for t_,sy in ds:
                    for s_ in [sy,-sy]:
                        v,w=slope(t_,s_);h=max(len(N),len(D))-1
                        den=hv(D,v,w,h);num=hv(N,v,w,h)
                        if not den:out['poles'].append([str(t_),str(s_)]);continue
                        x,rm=divmod(num,den)
                        if rm:continue
                        hit=dict(t=str(t_),s=str(s_),x=str(x))
                        if x>0:
                            c_=12*t_*t_+19*t_+8;b_=12*t_+7
                            F=(1+x)*(1+b_*x)*(1+c_*x);rr=math.isqrt(F);assert rr*rr==F
                            hit.update(y=str(rr),known=x in known(t_,sy))
                        out['integral'].append(hit)
            data=(json.dumps(out,separators=(',',':'))+'\n').encode()
            file.write_bytes(gzip.compress(data,mtime=0))
            print(id,j,'done',len(N),len(D),'bounds',len(str(B)),out['integral'],flush=True)
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    program([int(s) for s in sys.argv[1:]] or list(range(41)))
