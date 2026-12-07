"""Independently verify each spectral pencil using exact rational polynomial arithmetic."""
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

folder = Path(__file__).resolve().parent
rows = {int(i): (int(n), w) for i,tag,n,w in map(str.split, (folder.parent / 'models.tsv').read_text().splitlines())}
certificates = json.loads((folder / 'binary-physical-rank-certificates.json').read_text())

def trim(p):
    p = list(map(F,p))
    while p and not p[-1]:
        p.pop()
    return p

def add(a,b,k=1):
    return trim([(a[i] if i<len(a) else 0)+k*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])

def mult(a,b):
    out=[F(0)]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return trim(out)

def normalized(p):
    p=trim(p)
    return [z/p[-1] for z in p] if p else []

def divide(p,q):
    q=trim(q)
    assert q
    p=trim(p)
    out=[F(0)]*max(0,len(p)-len(q)+1)
    while len(p)>=len(q):
        n=len(p)-len(q)
        x=p[-1]/q[-1]
        out[n]=x
        p=add(p,[F(0)]*n+q,-x)
    return trim(out),p

def gcd(p,q):
    while q:
        p,q=q,divide(p,q)[1]
    return normalized(p)

def check(r):
    n,word=rows[r['id']]
    assert n==r['n']
    labels=dict(zip(combinations(range(n),2),map(int,word),strict=True))
    def key(i,j):
        return 4 if i==j else labels[tuple(sorted([i,j]))]
    basis=r['palette']
    assert len(basis)==4 and len(r['physical_rhombi'])==2
    for frame in r['physical_rhombi']:
        a,b,c,d,x=frame['sites']
        assert len({a,b,c,d})==4 and len({key(i,j) for i in [a,b] for j in [c,d]})==1
        u=[0]*5
        for sign,p in [(1,x),(-1,a)]:
            for k,i in [(1,a),(1,b),(-1,c),(-1,d)]:
                u[key(i,p)]+=sign*k
        assert u[:4]==frame['coeff']
        for j in [0,1]:
            assert sum(z*t[j] for z,t in zip(u[:4],basis,strict=True))==0
    a,b=r['pivot']
    u,v=[row['coeff'] for row in r['physical_rhombi']]
    assert u[a]*v[b]!=u[b]*v[a]
    for i,j in enumerate(r['free']):
        assert basis[j]==[r['denominator']*int(i==k) for k in [0,1]]
    all_gram=[]
    for row in r['gram_witnesses']:
        abc=row['sites']
        a,b,c,d,e,f=[basis[key(x,y)] for x,y in combinations(abc,2)]
        u,v,w=add(add(a,b),d,-1),add(add(a,c),e,-1),add(add(b,c),f,-1)
        pos=add(mult(mult(u,v),w),mult(mult(a,b),c),4)
        neg=add(add(mult(a,mult(w,w)),mult(b,mult(v,v))),mult(c,mult(u,u)))
        poly=add(pos,neg,-1)
        assert poly==trim(row['coefficients'])
        all_gram.append(poly)
    g=[]
    for poly in all_gram:
        g=gcd(g,poly)
    assert g==normalized(r['gcd'])
    illegal=[normalized(x) for x in basis]+[normalized(add(x,y,-1)) for x,y in combinations(basis,2)]
    for factor in r['removed']:
        assert normalized(factor) in illegal
        g,rem=divide(g,factor)
        assert not rem
    assert normalized(g)==normalized(r['reduced'])
    if len(g)==3:
        from math import isqrt
        p,q,s=r['reduced']
        discriminant=q*q-4*p*s
        assert discriminant>0 and isqrt(discriminant)**2!=discriminant
    else:
        assert len(g)==2
    return len(g)-1

degrees=[check(row) for row in certificates]
print(json.dumps({'fully_verified_pencils':len(degrees), 'linear':degrees.count(1),'irreducible_quadratic':degrees.count(2)},sort_keys=True))
