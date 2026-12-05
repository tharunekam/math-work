"""Classify cubic contact residuals with a bounded homogeneous denominator factor."""
from math import lcm,isqrt
from fractions import Fraction
import json
from conic_sections import P,vec,root
from conic_divisors import g0,identity,rev,bound_factor,roots_at,pell,hval,marks
from functools import lru_cache
@lru_cache(maxsize=4096)
def points(bound):return pell(bound)
def check(H):
    while len(H)>1 and not H[0]:H=H[1:]
    if len(H)==1:
        assert H[0].degree()==0
        return dict(method='constant after removing zero')
    g=H[1]
    for a in H[2:]:g=g.gcd(a)
    options=[];deg=max(p.degree() for p in H)
    for p,e in g.factor()[1]:
        if p.gcd(g0).degree()>0:continue
        I=identity(p,H[0]);J=identity(rev(p,p.degree()),rev(H[0],deg))
        N=lcm(I[0],J[0]);bound=bound_factor(p,N)
        options.append((bound,p.degree(),N,vec(p)))
    if not options:return None
    B,_,N,coef=min(options);p=P(coef);pts=points(B);tested=[];hits=[]
    for u,v,delta,t,s in pts:
        val=hval(p,u,v)
        if val and N%val:continue
        # Bézout excludes a true zero at an integral parameter.
        assert val
        tested.append([u,v])
        for xx in roots_at(H,u,v):
            if xx.denominator==1 and xx>0:
                x=int(xx);F=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x)
                assert isqrt(F)**2==F
                hits.append([t,x,x in marks(t,s)])
    return dict(method='divisor',factor=coef,N=N,bound=B,parameters=len(pts),surviving=tested,positive=hits)
def run():
    table=root/'hermite-cubics.jsonl';out=root/'hermite-divisor.jsonl'
    done={(tuple(v['nodes']),tuple(v['signs'])) for v in map(json.loads,out.read_text().splitlines())} if out.exists() else set()
    with out.open('a') as f:
        for row in map(json.loads,table.read_text().splitlines()):
            for r in row['rows']:
                key=(tuple(row['nodes']),tuple(r['signs']))
                if key in done:continue
                v=check(list(map(P,r['H'])))
                f.write(json.dumps(dict(nodes=key[0],signs=key[1],proof=v),separators=(',',':'))+'\n');f.flush()
                if v and any(not known for t,x,known in v.get('positive',[])):print('NEW',key,v,flush=True)
if __name__=='__main__':run()
