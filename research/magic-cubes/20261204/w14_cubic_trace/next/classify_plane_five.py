"""Exact certificate for all five-visible-point complements."""
from itertools import combinations
from collections import Counter
from plane_support import candidates, test, certify

# Rational Eisenstein integer pairs, using omega^2=-1-omega.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def mul(a,b):
    r,s=a;x,y=b
    return r*x-s*y,r*y+s*x-s*y
def det(a,b,c):
    d=(0,0)
    for j in range(3):
        d=add(d,mul(a[j],add(mul(b[(j+1)%3],c[(j+2)%3]),neg(mul(b[(j+2)%3],c[(j+1)%3])))))
    return d
def normal(rows):
    for a,b,c in combinations(rows,3):
        n=[]
        for i in range(4):
            keep=[j for j in range(4) if j!=i]
            d=det(*[[r[j] for j in keep] for r in (a,b,c)])
            n.append(neg(d) if i%2 else d)
        if any(x!=(0,0) for x in n):
            for r in rows:
                d=(0,0)
                for w,v in zip(n,r):d=add(d,mul(w,v))
                assert d==(0,0)
            return n
    raise ValueError('plane undetermined')
def classify(s):
    c=certify(s)
    if c!=('open',):return 'projected length at most two'
    rows={i//27 for i,m in s}
    assert len(rows)==1
    if rows=={2}:
        return 'boundary tangent' if max(m for i,m in s)>1 else 'infinity plane'
    assert all(m==1 for i,m in s)
    roots=((1,0),(0,1),(-1,-1))
    A=[[roots[i//9%3],roots[i//3%3],roots[i%3],roots[0]] for i,m in s]
    n=normal(A)
    if (0,0) in n:return 'one seed, omitted coordinate'
    sgn=[1 if a==neg(n[3]) else -1 if a==n[3] else 0 for a in n[:3]]
    assert sorted(sgn)==[-1,1,1]
    return f'quartic plane seed {next(iter(rows))} negative axis {sgn.index(-1)+1}'
if __name__=='__main__':
    d=test(103,7);C=candidates(d)
    print('prime 103 parameter 7')
    print('total support lists',len(C))
    for name,n in sorted(Counter(map(classify,C)).items()):print(name,n)
