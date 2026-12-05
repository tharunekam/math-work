"""Classify the remaining cubic contacts by quadratic gaps, signs, and rational sections."""
import json
from fractions import Fraction as F
from math import lcm,isqrt
from flint import fmpq,fmpz
from conic_sections import P,Q,Rat,root,vec
from conic_divisors import g0,rev,identity,pell,marks,roots_at,bound_factor,coeff_bound
from conic_branches import sign_at_endpoint,analyze,G,known
from conic_runge import div_order
from newton_conic import edges

def finite(H,B):
    pts=pell(B);new=[]
    for u,v,delta,t,s in pts:
        for q in roots_at(H,u,v):
            if q.denominator==1 and q>0 and int(q) not in marks(t,s):new.append([t,int(q)])
    return dict(bound=B,parameters=len(pts),new_inputs=new)

def rational_section(z,H,fam):
    if known(Q(z.n),Q(z.d),fam):return dict(reason='known')
    s,b=sign_at_endpoint(z.n);d,c=sign_at_endpoint(z.d)
    if s*d<=0:return dict(reason='nonpositive',**finite(H,max(b,c)))
    opts=[];n=max(z.n.degree(),z.d.degree())
    for p,e in z.d.factor()[1]:
        if p.gcd(g0).degree()>0:continue
        a=identity(p,z.n);b=identity(rev(p,p.degree()),rev(z.n,n))
        opts.append(bound_factor(p,lcm(a[0],b[0])))
    if opts:return dict(reason='denominator',**finite(H,min(opts)))
    k=div_order(z.d);den=z.d//(g0**k);assert den.degree()==0
    a=Q(z.n)/int(den[0]);L=int(a.denom())*32**k
    for _ in range(k):a,r=divmod(a,G)
    if a.degree()>0:
        c=a.leading_coefficient()*L;assert c.q==1
        return dict(reason='leading denominator',**finite(H,abs(int(c))))
    return dict(reason='fixed lattice',power=k,num=vec(z.n),den=vec(z.d))

def field_root(p):
    a,b=F(int(p[0])),F(int(p[1]))
    def rt(x):
        if x<0:return None
        v,w=isqrt(x.numerator),isqrt(x.denominator)
        return F(v,w) if v*v==x.numerator and w*w==x.denominator else None
    def qq(x):return fmpq(x.numerator,x.denominator)
    if not b:
        c=rt(a)
        if c is not None:return Q([qq(c)])
        c=rt(a/33)
        return None if c is None else Q([0,qq(c)])
    norm=rt(a*a-33*b*b)
    if norm is not None:
        for sg in (1,-1):
            c=rt((a+sg*norm)/2)
            if c:return Q([qq(c),qq(b/(2*c))])
    return None

def square_gap(H,D):
    order=div_order(D)
    if order%2:return None
    r=order//2;f=D//(g0**order);d=max(p.degree() for p in H)-order
    y=field_root(f%g0)
    if y is None:return None
    common,inv,_=(2*y).xgcd(G);assert common==1
    k=d//2+1
    for j in range(1,k):
        a,b=divmod(Q(f)-y*y,G**j);assert not b
        y+=((a*inv)%G)*G**j
    L=int(y.denom());p=y.numer();R,rem=divmod(L*L*f-p*p,g0**k);assert R and not rem
    H0,K=coeff_bound(p);Ar=sum(abs(int(a))*6**i for i,a in enumerate(R.coeffs()))
    U=2*H0*32**k*Ar;B=isqrt(14*H0*K)+1;c=abs(int(p[d+1]))*32**(d//2)
    if c:
        assert d%2==0;B=max(B,isqrt(14*c*(12*c+2))+1);U*=2*(12*c+2)
    _,ex=sign_at_endpoint(R);B=max(B,ex,int(fmpz(U).root(2*k-d))+1)
    return dict(reason='square gap',lift=vec(p),scale=L,order=r,**finite(H,B))

def classify(H,fam):
    while not H[0]:H=H[1:]
    if len(H)==2:return dict(reason='split',sections=[rational_section(Rat(-H[0],H[1]),H,fam)])
    C,B,A=H;D=B*B-4*A*C
    try:rt=D.sqrt()
    except Exception:rt=None
    if rt is not None:
        return dict(reason='split',sections=[rational_section(Rat(-B+sg*rt,2*A),H,fam) for sg in (-1,1)])
    s,b=sign_at_endpoint(D)
    if s<0:return dict(reason='negative discriminant',**finite(H,b))
    found=square_gap(H,D)
    if found:return found
    v=analyze(H,edges(H),fam);return dict(reason='isolated' if 'parameters' in v else 'open',**v)

def run():
    def key(a):return tuple(a['nodes']),tuple(a['signs'])
    fam=json.loads((root/'five-conic-family.json').read_text())
    missing={key(a) for l in (root/'hermite-divisor.jsonl').read_text().splitlines() if not (a:=json.loads(l))['proof']}
    path=root/'hermite-remaining.jsonl';done={key(a) for a in map(json.loads,path.read_text().splitlines())} if path.exists() else set()
    with path.open('a') as out:
        for l in (root/'hermite-cubics.jsonl').read_text().splitlines():
            a=json.loads(l)
            for r in a['rows']:
                k=tuple(a['nodes']),tuple(r['signs'])
                if k not in missing or k in done:continue
                v=classify(list(map(P,r['H'])),fam)
                out.write(json.dumps(dict(nodes=k[0],signs=k[1],proof=v),separators=(',',':'))+'\n');out.flush()
                print(k,v['reason'],flush=True)
if __name__=='__main__':run()
