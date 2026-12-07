"""Replay the exact finite exponent constraints used by each principal native receipt."""
import json
import math
from functools import cache
from pathlib import Path


@cache
def logs(p):
    assert p>2 and all(p%k for k in range(2,math.isqrt(p)+1))
    for g in range(2,p):
        values={}
        v=1
        for i in range(p-1):
            if v in values: break
            values[v]=i
            v=v*g%p
        if len(values)==p-1: return values
    raise AssertionError(p)


def rank(vectors,ell):
    pivots={}
    for vector in vectors:
        row=[x%ell for x in vector]
        for k in range(len(row)):
            if not row[k]: continue
            if k not in pivots:
                pivots[k]=[x*pow(row[k],-1,ell)%ell for x in row]
                break
            row=[(x-row[k]*v)%ell for x,v in zip(row,pivots[k])]
    return len(pivots)


def audit(log,report,F):
    out=report['result']
    primes={p:rs for _,p,rs in (json.loads(x.strip()) for x in log.splitlines() if x.lstrip().startswith('["prime",'))}
    signs=next(json.loads(x.strip())[1:] for x in log.splitlines() if x.lstrip().startswith('["signs",'))
    assert list(map(int,report['field']['F'])) in (F,F[::-1])
    F=list(map(int,report['field']['F']))
    L=int(report['field']['L']); H=int(report['field']['h'])
    assert H==1
    needed={tuple(v[s]) for v in out['steps'] for s in ('source','target')}
    needed.add((out['contradiction']['p'],out['contradiction']['m']))
    moduli={m for p,m in needed}
    for ell in {k for m in moduli for k in range(2,m+1) if m%k==0 and all(k%d for d in range(2,math.isqrt(k)+1))}:
        cs=out['rankCertificates'][str(ell)]
        vectors=[]
        for c in cs:
            p=c['p']; r=c['r']; row=next(t for t in primes[p] if t[0]==r)
            lg=logs(p)
            v=([lg[p-1]] if ell==2 else [])+[lg[row[1]],lg[row[2]]]
            assert [x%ell for x in v]==c['v']
            vectors.append(v)
        assert rank(vectors,ell)==(3 if ell==2 else 2)

    @cache
    def possibilities(p,m):
        lg=logs(p); assert (p-1)%m==0
        rows=primes[p]; assert rows and len({r[0] for r in rows})==len(rows)
        coeff=[x%p for x in F]
        def ff(s,t): return sum(v*s**(4-i)*t**i for i,v in enumerate(coeff))%p
        fourth={}
        for v in range(1,p): fourth.setdefault(pow(v,4,p),[]).append(v)
        vals=set()
        for s,t in [(z,1) for z in range(p)]+[(1,0)]:
            q=ff(s,t)
            if not q: continue
            for k in fourth.get(H*pow(q,-1,p)%p,[]):
                vals.add(tuple((lg[(k*(L*s-r*t))%p]-lg[a])%m for r,u,v,a in rows))
        us=[(lg[u],lg[v]) for r,u,v,a in rows]
        allowed=set()
        for e1 in range(m):
            for e2 in range(m):
                for sgn in (0,1):
                    if m%2==0 and signs[2]*signs[0]**(e1%2)*signs[1]**(e2%2)!=signs[3]: continue
                    if tuple((sgn*lg[p-1]+e1*u+e2*v)%m for u,v in us) in vals:
                        allowed.add((sgn,e1,e2))
        return allowed

    current={pm:possibilities(*pm) for pm in needed}
    for step in out['steps']:
        source=tuple(step['source']); target=tuple(step['target'])
        d=math.gcd(source[1],target[1]); assert d==step['gcd']
        def project(t): return (t[0],t[1]%d,t[2]%d)
        avail={project(t) for t in current[source]}
        assert len(current[target])==step['before']
        current[target]={t for t in current[target] if project(t) in avail}
        assert len(current[target])==step['after']
    final=out['contradiction']
    assert current[final['p'],final['m']]==set()
    return len(needed),len(out['steps'])
