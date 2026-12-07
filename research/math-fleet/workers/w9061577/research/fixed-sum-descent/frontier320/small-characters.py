"""Independently audit the three remaining small character obstructions."""
import json
from pathlib import Path

import network

folder=Path(__file__).resolve().parent
worker=folder.parents[2]
cases=json.loads((folder/'small-characters.json').read_text())

for case in cases:
    tag=case['tag']; p=case['rule']['p']
    file=worker/'verification/304-309-units'/tag/(tag+'.log')
    raw=file.read_text().splitlines()
    ps={q:r for _,q,r in (json.loads(s) for s in raw if s.lstrip().startswith('["prime",'))}
    rows=case['rows']; assert ps[p]==rows
    for ell,certificate in case['ranks'].items():
        ell=int(ell); vectors=[]
        for q,t,a,b,c,expected in certificate:
            assert [t,a,b,c] in ps[q]
            log=network.logs(q)
            v=([log[q-1]] if ell==2 else [])+[log[a],log[b]]
            assert [x%ell for x in v]==expected
            vectors.append(v)
        assert network.rank(vectors,ell)==(3 if ell==2 else 2)
    F=list(map(int,case['field']['F'])); L=int(case['field']['L'])
    def form(s,t): return sum(v*s**(4-i)*t**i for i,v in enumerate(F))%p
    def beta(s,t): return [(L*s-r*t)%p for r,a,b,c in rows]
    def char(v):
        x,y=v
        if p==13: return [pow(x*y,6,p)]
        if p==11: return [pow(x,5,p)*y%p]
        assert p==89
        return [pow(x,44,p),pow(y*pow(x,-1,p),11,p)]
    e=case['result']
    assert [char([p-1,p-1]),*(char([r[i] for r in rows]) for i in (1,2,3))]==e['imgs']
    points=[(s,t) for s in range(p) for t in range(p) if form(s,t)==1]
    assert len(points)==case['rule']['points']
    vals=[char(beta(s,t)) for s,t in points]
    t=char([r[3] for r in rows])
    assert e['passing']==[sum(v[i]==x for v in vals) for i,x in enumerate(t)]
    assert vals.count(t)==e['joint']==0
    ctrl=e['control']; s,u=ctrl['point']
    assert form(s,u)==1
    aa=[v*pow(a*a*b**3,-1,p)%p for v,(r,a,b,c) in zip(beta(s,u),rows)]
    assert aa==ctrl['alpha'] and char(aa)==ctrl['required']
    assert vals.count(char(aa))==ctrl['passing']>0
    print(f"{tag}: all {len(vals)} quartic points excluded, positive control {ctrl['passing']}")
