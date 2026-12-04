"""Bind the surviving lifted disks to signed, exact control points."""
import ast
import json
import sys
from collections import defaultdict
from pathlib import Path

base=Path(__file__).resolve().parent
poly,quadratic,quartic,curves=json.loads((base/'algebra.json').read_text())
result=json.loads(Path(sys.argv[2]).read_text())
rows=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
logs=defaultdict(list)
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith('ELOG '):
        k,i,root,order,coeff=ast.literal_eval(line[5:])
        logs[k].append((root,order,coeff))
    if line.startswith('QJET '):
        k,i,t,*jet=ast.literal_eval(line[5:])
        rows[k][t][i].append(jet)

def ev(poly,x,p):
    y=0
    for c in reversed(poly):y=(y*x+c)%p
    return y

def det(m,p):
    m=[r[:] for r in m]
    d=1
    for j in range(len(m)):
        i=next((i for i in range(j,len(m)) if m[i][j]%p),None)
        if i is None:return 0
        if j!=i:m[i],m[j]=m[j],m[i];d=-d
        a=m[j][j]%p;d=d*a%p
        for h in range(j+1,len(m)):
            b=m[h][j]*pow(a,-1,p)%p
            m[h]=[(z-b*u)%p for z,u in zip(m[h],m[j])]
    return d%p

for k,T0,de,qq,gg,ee,seeds in curves:
    output=result[str(k)];p=output['prime'];d=len(seeds)
    roots=[r for r in range(p) if ev(poly,r,p)==0]
    assert roots==[v[0] for v in logs[k]]
    squares={x*x%p for x in range(p)}
    rootsets=defaultdict(list)
    for i,root in enumerate(roots,1):
        field=lambda v: ev(v[1],root,p)*pow(v[0],-1,p)%p
        coeff=[field(v) for v in gg];q=field(qq)
        assert coeff[-1] and coeff[0]==q*q%p and q
        assert all(ev(coeff,(t-T0)%p,p)!=0 or ev([j*coeff[j] for j in range(1,5)],(t-T0)%p,p)
                   for t in range(p))
        for t in range(p+1):
            value=coeff[4] if t==p else ev(coeff,t-T0,p)
            if value in squares:
                rootsets[t].append(value)
    common={t for t,v in rootsets.items() if len(v)==len(roots)}
    assert set(rows[k])==common
    for t in common:
        for i,val in enumerate(rootsets[t],1):
            listed=[a[0] for a in rows[k][t][i]]
            assert len(set(listed))==len(listed)==(1 if val==0 else 2)
            assert all(x*x%p==val for x in listed)
    from itertools import combinations
    minor=next(a for sub in combinations(logs[k],d) if (a:=det([m[:d] for _,_,m in sub],p)))
    assert minor
    expected={}
    for j,(num,den,w,xx,yy) in enumerate(seeds):
        t=num*pow(den,-1,p)%p
        ords=[ev(w[1],r,p)*pow(w[0],-1,p)%p for r in roots]
        for sign in (1,-1):
            vector=[0]*d
            if sign<0:vector[0]=1
            vector[j]+=sign
            key=t,tuple(sign*v%p for v in ords)
            assert key not in expected
            expected[key]=vector
    seen=set()
    for z in output['survivors']:
        key=z['direction'],tuple(z['ordinates']);v=expected[key]
        assert z['rank']==d and z['m']==[a%p for a in v]
        assert z['next']==[((a-(a%p))//p)%p for a in v]
        assert key not in seen;seen.add(key)
    assert seen==set(expected)
    print('CLASS',k,'prime',p,'unit minor',minor,'common directions',len(common),
          'signed control disks',len(seen))
