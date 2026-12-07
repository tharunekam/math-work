"""Verify every exact homogeneous equation using only the original root table and integer arithmetic."""
import itertools as it
import json
from functools import reduce
from math import gcd
from pathlib import Path

folder=Path(__file__).resolve().parent
catalog={int(i):(int(n),w) for i,tag,n,w in map(str.split,(folder.parent/'models.tsv').read_text().splitlines())}
final={r['id']:r for r in json.loads((folder/'saturated-four-distance-ideals.json').read_text())}

def primitive(v):
    g=reduce(gcd,(abs(a) for a in v),0)
    if not g:
        return v
    if next(a for a in v if a)<0:
        g=-g
    return [x//g for x in v]

def remainder(v,known):
    v=primitive(list(v))
    for k,r in sorted(known.items()):
        if v[k]:
            v=primitive([r[k]*x-v[k]*y for x,y in zip(v,r,strict=True)])
    return v

def verify(item):
    rid=item['id']
    n,w=catalog[rid]
    k=1+max(map(int,w))
    labels=dict(zip(it.combinations(range(n),2),map(int,w),strict=True))
    def label(i,j):
        return k if i==j else labels[tuple(sorted((i,j)))]
    mons={d:list(it.combinations_with_replacement(range(k),d)) for d in [1,2,3]}
    positions={d:{m:j for j,m in enumerate(ms)} for d,ms in mons.items()}
    def multiply(u,v,d):
        out=[0]*len(mons[d+1])
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                if x and y:
                    out[positions[d+1][tuple(sorted((i,)+mons[d][j]))]]+=x*y
        return out
    def gram(i,j):
        r=[0]*(k+1)
        for s,t,c in [(0,i,1),(0,j,1),(i,j,-1)]:
            r[label(s,t)]+=c
        return r[:k]
    known={1:{},2:{},3:{}}
    previous=[]
    factors={tuple(int(i==j) for j in range(k)) for i in range(k)}
    factors|={tuple(int(i==j)-int(h==j) for j in range(k)) for i,h in it.combinations(range(k),2)}
    for step in item['history']:
        d=step['degree']
        at=step['pivot']
        source=step['origin']
        kind=source['kind']
        q=[0]*len(mons[d])
        if kind=='gram':
            assert d==3
            a,b=source['left'],source['right']
            for perm in it.permutations(range(3)):
                sign=(-1)**sum(perm[i]>perm[j] for i,j in it.combinations(range(3),2))
                x,y,z=[gram(a[i],b[perm[i]]) for i in range(3)]
                val=multiply(x,multiply(y,z,1),2)
                q=[u+sign*v for u,v in zip(q,val,strict=True)]
        elif kind=='rhombus':
            assert d==1
            a,b,c,e,p=source['frame']
            assert len({a,b,c,e})==4 and len({label(i,j) for i in (a,b) for j in (c,e)})==1
            allcols=[0]*(k+1)
            for pin,sgn in [(p,1),(a,-1)]:
                for i,sgn2 in [(a,1),(b,1),(c,-1),(e,-1)]:
                    allcols[label(i,pin)]+=sgn*sgn2
            q=allcols[:k]
        elif kind=='multiply':
            pd,original=previous[source['row']]
            assert pd+1==d
            q=multiply([int(i==source['variable']) for i in range(k)],original,pd)
        elif kind=='divide':
            factor=source['factor']
            assert tuple(factor) in factors
            q=list(map(int,source['preimage']))
            assert not any(remainder(multiply(factor,q,d),known[d+1]))
        else:
            raise ValueError(kind)
        checked=remainder(q,known[d])
        assert any(checked) and checked==list(map(int,step['coeff']))
        assert at==next(i for i,v in enumerate(checked) if v) and at not in known[d]
        known[d][at]=checked
        previous.append((d,checked))
    for d,name in [(1,'linear'),(2,'quadratic'),(3,'cubic')]:
        target=final[rid][name]
        assert len(target)==len(known[d])
        assert all(not any(remainder(list(map(int,row)),known[d])) for row in target)
    return len(previous)

if __name__=='__main__':
    files=sorted((folder/'saturation-history').glob('*.jsonl'))
    items=[json.loads(line) for f in files for line in f.read_text().splitlines()]
    assert len(items)==len(final) and {r['id'] for r in items}==set(final)
    count=sum(map(verify,items))
    print(json.dumps({'physical_roots':len(items),'verified_row_steps':count},sort_keys=True))
