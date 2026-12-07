from fractions import Fraction as F
from itertools import product
from collections import Counter
import json, math, random


def rank(cols):
    rows=[list(map(F,c)) for c in cols]
    if not rows: return 0
    pos=0
    for j in range(len(rows[0])):
        pivot=next((i for i in range(pos,len(rows)) if rows[i][j]),None)
        if pivot is None: continue
        rows[pivot],rows[pos]=rows[pos],rows[pivot]
        den=rows[pos][j]
        rows[pos]=[x/den for x in rows[pos]]
        for i in range(pos+1,len(rows)):
            t=rows[i][j]
            rows[i]=[x-t*y for x,y in zip(rows[i],rows[pos])]
        pos+=1
    return pos


def test_allocation(vs,ps,h=3):
    n=len(ps); mask=2**n-1
    subsets=list(range(mask+1))
    bits=lambda s:[i for i in range(n) if s>>i&1]
    r=[rank([vs[i] for i in bits(s)]) for s in subsets]
    p=[sum(ps[i] for i in bits(s)) for s in subsets]
    exc=[p[s]-2*h*r[s] for s in subsets]
    top=max(exc); winners=[s for s in subsets if exc[s]==top]
    core=mask
    for s in winners: core &= s
    assert core in winners
    for s in subsets:
        if s&core==0:
            assert p[s] <= 2*h*(r[s|core]-r[core])
    if not top:
        return [0,0,0]
    # Exact integer-scaled version of the strictly dominated base allocation.
    t=2*n+1
    x=[0]*n
    allowed=[s for s in subsets if (s&core)==s]
    for i in bits(core):
        x[i]=min([t*ps[i]-1]+[t*2*h*r[s]-sum(x[j] for j in bits(s))
                             for s in allowed if s>>i&1])
    assert sum(x)==t*2*h*r[core]
    assert all(sum(x[j] for j in bits(s))<=t*2*h*r[s] for s in allowed)
    for i in bits(core):
        # Decrease one core exponent by 1/2; the strict integer face gap protects the core.
        new=[F(exc[s])-(F(1,2) if s>>i&1 else 0) for s in subsets]
        assert max(new)==top-F(1,2)
        assert [s for s in subsets if new[s]==max(new)]==winners
    return [top,p[core],core.bit_count()]


def exact_moment(ps):
    row=[0,1,4,13];weights=[1,2,3,4]
    def power(k):
        out={0:1}
        for _ in range(k):
            nxt=Counter()
            for t,x in out.items():
                for a,y in zip(row,weights): nxt[t+a]+=x*y
            out=nxt
        return out
    def corr(poly):
        out=Counter()
        for a,x in poly.items():
            for b,y in poly.items(): out[a-b]+=x*y
        return out
    powers=[power(k//2) for k in ps]
    cs=[corr(x) for x in powers]
    diagonal=sum(z*cs[0][-d]*cs[1][-d] for d,z in cs[2].items())
    joint=Counter()
    for a,x in powers[0].items():
        for b,y in powers[1].items():
            for c,z in powers[2].items(): joint[(a+c,b+c)] += x*y*z
    assert diagonal==sum(v*v for v in joint.values())
    hnorm=lambda s:sum(x*x for x in power(s//2).values())
    if ps==(4,4,4): assert diagonal<=hnorm(6)**2
    if ps==(8,2,4): assert diagonal<=hnorm(8)*hnorm(6)
    if ps==(8,8,8): assert diagonal<=hnorm(12)**2
    return str(diagonal)


rng=random.Random(41); examples={}
three=[(1,0),(0,1),(1,1)]
for ps in [(4,4,4),(5,5,5),(8,2,4),(8,8,8),(1,1,12),(7,5,5)]:
    examples[str(ps)]={'face':test_allocation(three,ps)}
    if all(x%2==0 for x in ps):
        examples[str(ps)]['exact_integer_torus_moment']=exact_moment(ps)
assert examples[str((5,5,5))]['face']==[3,15,3]
assert examples[str((8,2,4))]['face']==[2,8,1]
cases=0; positive=0; tied=0
for _ in range(800):
    d=rng.randrange(1,4); k=rng.randrange(1,7)
    rows=[]
    while len(rows)<k:
        v=tuple(rng.randrange(-2,3) for _ in range(d))
        if any(v):rows.append(v)
    ps=[rng.randrange(1,13) for _ in range(k)]
    delta,_,c=test_allocation(rows,ps)
    cases+=1; positive+=int(delta>0)
print(json.dumps({'exact_rational_face_tests':cases,'overloaded':positive,
                  'examples':examples,'face_fields':['excess','core_exponent_sum','core_size']},indent=2))
