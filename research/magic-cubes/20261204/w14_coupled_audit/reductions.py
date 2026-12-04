"""Reconstruct every native elliptic reduction and every projective quotient table."""
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from sympy import primerange

here=Path(__file__).resolve().parent
src=here.parent/'root/coupled'
triad=here.parent/'w14_constructive/triad26'
load=lambda f:json.loads(f.read_text())
ranks=(7,9,10)
bases=[load(triad/f'base{r}.json') for r in ranks]
ds=[int(b['D']) for b in bases]
raw=[[tuple(map(Fraction,P)) for P in b['ordinary']] for b in bases]


def add(P,Q,p):
    if P is None or Q is None:
        return Q if P is None else P
    x,y=P
    u,v=Q
    if x==u and (y+v)%p==0:
        return None
    s=(3*x*x*pow(2*y,-1,p) if x==u else (y-v)*pow(x-u,-1,p))%p
    w=(s*s-x-u)%p
    return (w,(s*(x-w)-y)%p)


def reduce(P,p):
    if P[0].denominator%p==0:
        assert P[1].denominator%p==0
        return None
    return tuple(x.numerator*pow(x.denominator,-1,p)%p for x in P)


def cyclic(P,p):
    seq=[None]
    q=P
    while q is not None:
        seq.append(q)
        q=add(q,P,p)
    return seq


def image(gens,p):
    points={None}
    for P in gens:
        if P in points:
            continue
        seq=cyclic(P,p)
        points={add(A,B,p) for A in points for B in seq}
    return points


def proj(P,d,p):
    if P is None:
        return p-1
    x,y=P
    u,v=(36*d+y)%p,(36*d-y)%p
    assert u or v
    return (u*pow(v,-1,p))%p if v else p


def local(pts,gens,d,p,m):
    H=set()
    for P in pts:
        Q=None
        for _ in range(m):
            Q=add(Q,P,p)
        H.add(Q)
    blocks={}
    for P in pts:
        if P in blocks:
            continue
        B=frozenset(add(P,Q,p) for Q in H)
        for R in B:
            blocks[R]=B
    key=lambda P:(-1,-1) if P is None else P
    reps=sorted({min(v,key=key) for v in blocks.values()},key=key)
    labels={P:i for i,R in enumerate(reps) for P in blocks[R]}
    cosets=[{proj(Q,d,p) for Q in blocks[R]} for R in reps]
    axis=dict(image_order=len(pts),m_image_order=len(H),
              generator_labels=[labels[P] for P in gens],
              addition_table=[[labels[add(P,Q,p)] for Q in reps] for P in reps])
    return axis,cosets


def triples(sets,p):
    excluded=[]
    reg=bnd=0
    for i,A in enumerate(sets[0]):
        for j,B in enumerate(sets[1]):
            products={x*y%p for x in A for y in B if 0<x<p and 0<y<p}
            needs={pow(x,-1,p) for x in products}
            for k,C in enumerate(sets[2]):
                if C&needs:
                    reg+=1
                elif any(0 in S and p in T for h,S in enumerate((A,B,C)) for l,T in enumerate((A,B,C)) if h!=l):
                    bnd+=1
                else:
                    excluded.append([i,j,k])
    return reg,bnd,excluded


def eleven():
    old=load(src/'eleven_counts.json')
    vals=[]
    forms=[]
    for r,d,G,rec in zip(ranks,ds,raw,old['rank_axes']):
        pts=image([reduce(P,11) for P in G],11)
        gen=tuple(rec['gen'])
        seq=cyclic(gen,11)
        assert set(seq)==pts and len(pts)==12
        forms.append([seq.index(reduce(P,11)) for P in G])
        assert forms[-1]==rec['ordinary_labels']
        vals.append([proj(P,d,11) for P in seq])
    good=[]
    for t in product(range(12),repeat=3):
        v=[vals[i][j] for i,j in enumerate(t)]
        if (0 in v and 11 in v) or (all(0<x<11 for x in v) and v[0]*v[1]*v[2]%11==1):
            good.append(t)
    assert len(good)==old['compatible_projective_labels']==166
    return forms,good


def main():
    receipt=load(src/'triad_image.json')
    expected={(x['p'],x['m']):x for x in receipt['obstructions']}
    assert receipt['primes']==[p for p in primerange(5,receipt['primes'][-1]+1) if all(d%p for d in ds)]
    rows=[]
    for p in receipt['primes']:
        gen=[[reduce(P,p) for P in G] for G in raw]
        pts=[image(G,p) for G in gen]
        for m in receipt['moduli']:
            ans=[local(P,G,d,p,m) for P,G,d in zip(pts,gen,ds)]
            ax,S=zip(*ans)
            r,b,f=triples(S,p)
            n=r+b+len(f)
            rows.append([p,m,n,r,b,len(f)])
            if f:
                R=expected.pop((p,m))
                assert f==R['forbidden'] and list(ax)==R['axes'] and n==R['total'] and n-len(f)==R['passing']
    assert not expected and rows==receipt['checks']
    eleven()
    print('Good prime and quotient tests',len(rows),'nonempty exclusion tables',len(receipt['obstructions']),'order-12 passing triples',166)

if __name__=='__main__':
    main()
