"""Exact finite étale algebra for two independently isolated unit phases."""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from math import factorial
import json,subprocess,sys
from flint import acb,arb,ctx,fmpq,fmpz_poly,fmpq_poly,fmpz_mpoly_ctx
ctx.prec=180
ring=fmpz_mpoly_ctx.get(('s','q'));S,Q=ring.gens()
x=fmpq_poly([0,1]);one=fmpq_poly([1]);zero=fmpq_poly([])
def lift(t):
    u=fmpz_poly([0,1]);p=fmpz_poly([]);n=len(t)-1
    for i,c in enumerate(t):p+=int(c)*u**(n-i)*(1+u*u)**i
    return p

def evaluate(p,v,J):
    z=zero
    for c in reversed(p.coeffs()):z=(z*v+c)%J
    return z

def mpval(f,v):
    out=ring.constant(0)
    for c in reversed(f.coeffs()):out=out*v+int(c)
    return out

@lru_cache(None)
def pieces(p,q):
    P,F=lift(p),lift(q)
    for lam in range(1,300):
        a=mpval(P,S-lam*Q);b=mpval(F,Q);r=a.resultant(b,'q')
        H=fmpz_poly([r.to_dict().get((i,0),0) for i in range(1+r.degrees()[0])])
        assert H.degree()==P.degree()*F.degree()
        if H.gcd(H.derivative()).degree()==0:
            return lam,[tuple(map(int,j.coeffs())) for j,e in H.factor()[1]]
    raise ArithmeticError('no separating element')

@lru_cache(None)
def field(p,q,lam,part):
    P,F=lift(p),lift(q);J=fmpq_poly(list(part));a=[];g=fmpq_poly(P)
    for i in range(P.degree()+1):
        a.append((g*((-lam)**i)/factorial(i))%J);g=g.derivative()
    b=[fmpq_poly([c]) for c in F.coeffs()]
    def trim(p):
        while p and not p[-1]:p.pop()
        return p
    def monic(y):
        inv=y[-1].xgcd(J)
        assert inv[0]==1
        return [(r*inv[1])%J for r in y]
    def rem(u,v):
        u=u.copy()
        while len(u)>=len(v):
            d=len(u)-len(v);t=u[-1]
            for i,w in enumerate(v):u[i+d]=(u[i+d]-t*w)%J
            trim(u)
        return u
    while b:
        b=monic(b);a,b=b,rem(a,b)
    assert len(a)==2 and a[1]==1
    qq=(-a[0])%J;pp=(x-lam*qq)%J
    assert not evaluate(P,pp,J) and not evaluate(F,qq,J)
    return J,pp,qq

def phase(box,sign):
    lo,hi=map(int,box);rad=arb(fmpq(lo+hi,2**102),fmpq(hi-lo,2**102))
    return acb(rad,sign*(1-rad*rad).sqrt())

def disc(poly,point):
    z=acb(0)
    for c in poly[::-1]:z=z*point+c
    return not z.contains(0)

@lru_cache(None)
def source(id):
    f=Path(__file__).with_name('mixed-axis-system-json.js')
    return json.loads(subprocess.check_output(['node',str(f),'%d'%id]))

@lru_cache(None)
def check(p,q,lam,part,id):
    J,pp,qq=field(p,q,lam,part)
    def val(terms):
        if not terms:return zero
        a=min(t[0] for t in terms);b=min(t[1] for t in terms);u=[one];v=[one]
        for _ in range(max(t[0] for t in terms)-a):u.append((u[-1]*pp)%J)
        for _ in range(max(t[1] for t in terms)-b):v.append((v[-1]*qq)%J)
        z=zero
        for i,j,c in terms:z+=int(c)*u[i-a]*v[j-b]
        return z%J
    r=source(id)
    if val(r['seed']):return ['nonzero seed']
    for k,guard in sorted(enumerate(r['guards']),key=lambda t:len(t[1])):
        if not val(guard):return ['zero guard',k]
    for k,group in enumerate(r['groups']):
        if all(val(g) for g in group):return ['unsatisfied label group',k]
    return ['survives']

def terminal(root,out):
    path=Path(root);P=json.loads((path/'native-physical/supports.json').read_text())['supports'];Q=json.loads((path/'reverse/supports.json').read_text())['supports']
    logs=[r for f in sorted((path/'pair-grades').glob('rows-*.json')) for r in json.loads(f.read_text())];assert [r['k'] for r in logs]==list(range(len(P)))
    result=[]
    for z in logs:
        k=z['k'];p=tuple(P[k]['poly'])
        for i,id,j,l,sign in z['residual']:
            q=tuple(Q[j]['poly']);lam,factors=pieces(p,q);s=phase(P[k]['realRoots'][i],1)+lam*phase(Q[j]['realRoots'][l],(-1)**sign)
            live=[f for f in factors if not disc(f,s)];assert live
            keys=[{'factor':list(map(str,f)),'witness':check(p,q,lam,f,id)} for f in live]
            result.append({'binding':[k,i,id,j,l,sign],'separatingWeight':lam,'pieces':keys})
    Path(out).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(len(result),sum(any(q['witness']==['survives'] for q in z['pieces']) for z in result))

if __name__=='__main__':terminal(sys.argv[1],sys.argv[2])
