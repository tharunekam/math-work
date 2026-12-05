"""Effectively determine integral specializations of generic rank-three sections on Sadowski's conic."""
from functools import lru_cache
from itertools import product
from math import gcd,isqrt,lcm
import json,sys
from flint import fmpq
from conic_sections import P,Q,Rat,root
from conic_branches import sign_at_endpoint
from conic_divisors import g0,hval,marks
from conic_runge import div_order
from check_conic import pell_two_steps

G=Q(g0)
chart=json.loads((root/'five-conic-family.json').read_text())
def quantities(key,den):
    return [Rat(P(p),P(chart[den])) for p in chart[key]]
a,b,c=quantities('coefficients','coefficient_denominator')
marks_x=quantities('inputs','input_denominator')
marks_y=quantities('ordinates','ordinate_denominator')
A=b*c;B=b+c+A;C=1+b+c
basis=[(marks_x[j],marks_y[j]) for j in (0,3,4)]
torsion=[None,(Rat(-1),Rat(0)),(-Rat(1)/b,Rat(0)),(-Rat(1)/c,Rat(0))]
def equal(r,q):return r.n==q.n and r.d==q.d
def rhs(x):return ((A*x+B)*x+C)*x+1
def add(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;z,w=q
    if equal(x,z):
        if equal(y,-w):return None
        assert equal(y,w);slope=(3*A*x*x+2*B*x+C)/(2*y)
    else:slope=(w-y)/(z-x)
    out=(slope*slope-B)/A-x-z
    return out,-y+slope*(x-out)
@lru_cache(maxsize=300)
def group(i,j,k):
    v=[i,j,k]
    for n,a in enumerate(v):
        if a:
            s=1 if a>0 else -1;v[n]-=s;x,y=basis[n]
            return add(group(*v),(x,s*y))
    return None
@lru_cache(maxsize=128)
def params(exponent):return pell_two_steps(1<<exponent)

def floor_in_field(u):
    a,b=u[0],u[1];c=lcm(int(a.q),int(b.q));i,j=int(c*a),int(c*b)
    n=isqrt(33*j*j)
    return ((i+n)//c if j>=0 else (i-n-1)//c),j==0 and i%c==0

def specialize(q,u,v):
    degree=max(q.n.degree(),q.d.degree())
    n,d=hval(q.n,u,v,degree),hval(q.d,u,v,degree)
    if not d:return None
    return n//d if n%d==0 else None

def integral_tail(x):
    n,d=x.n,x.d
    h=div_order(d);mod=G**h
    if h:
        unit=Q(d)//mod
        c,inv,_=unit.xgcd(mod);assert c==1
        part=(Q(n)*inv)%mod;assert part.degree()<2*h
    else:part=Q([])
    scale=int(part.denom())*32**h
    rest=scale*(x-Rat(part.numer(),int(part.denom())*g0**h))
    assert rest.d%g0
    if rest.n*rest.d.derivative()==rest.n.derivative()*rest.d:return None
    c,inv,_=Q(rest.d).xgcd(G);assert c==1
    end=(Q(rest.n)*inv)%G;floor,integral=floor_in_field(end)
    neighbors=[floor,floor+1] if not integral else [floor-1,floor,floor+1]
    guards=[rest.d]+[rest.n-z*rest.d for z in neighbors]
    cutoff=max(sign_at_endpoint(a)[1] for a in guards)
    return h,integral,cutoff

def classify(p):
    if p is None:return dict(method='identity')
    x,y=p;assert equal(y*y,rhs(x))
    known=marks_x+[v[0] for v in torsion[1:]]
    for i,m in enumerate(known):
        if equal(x,m):return dict(method='known',mark=i)
    n,d=x.n,x.d
    tail=integral_tail(x);assert tail is not None
    h,integral,cutoff=tail
    pts=[q for q in params(cutoff.bit_length()) if q[1]<=cutoff]
    valid=[]
    for u,v,_,t,s in pts:
        val=specialize(x,u,v)
        if val is not None and val>0:
            z=(1+val)*(1+(12*t+7)*val)*(1+(12*t*t+19*t+8)*val)
            assert isqrt(z)**2==z
            valid.append([t,val,val in marks(t,s)])
    return dict(method='principal part',order=h,endpoint_integer=integral,degree=max(n.degree(),d.degree()),cutoff=cutoff,parameters=len(pts),positive=valid)
def run(R):
    path=root/'pell-group-specializations.jsonl'
    done={tuple(a['word']):a for a in (map(json.loads,path.read_text().splitlines()) if path.exists() else [])}
    with path.open('a') as out:
        for radius in range(R+1):
            for i,j,k in product(range(-radius,radius+1),repeat=3):
                v=(i,j,k)
                if sum(map(abs,v))!=radius or next((x for x in v if x),1)<0:continue
                for t,T in enumerate(torsion):
                    key=(*v,t)
                    if key in done:continue
                    res=classify(add(group(*v),T));row=dict(word=key,**res);done[key]=row
                    out.write(json.dumps(row,separators=(',',':'))+'\n');out.flush()
                    if any(not r[-1] for r in res.get('positive',[])):print('NEW',row,flush=True)
            print(radius,len(done),flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 3)
