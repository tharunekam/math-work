#!/usr/bin/env python3
"""Exact finite regression, not an asymptotic proof or Lean kernel receipt."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from collections import Counter


def b3(s):
    sums = [sum(t) for t in combinations_with_replacement(s, 3)]
    return len(sums) == len(set(sums))


def subsets(a):
    for k in range(len(a)+1):
        yield from combinations(a, k)


def law(hist, seed):
    # Both support and probabilities depend on the entire ordered history.
    h = seed + sum((i+2)*(x+1) for i,x in enumerate(hist)) + len(hist)**2
    vals = [(h+v) % 7 for v in (0, 1, 3)]
    ws = (1, 2, 3) if h % 2 else (1, 4, 7)
    return {x:F(w,sum(ws)) for x,w in zip(vals,ws)}


def paths(seed, m):
    layer = [((), F(1), ())]
    for _ in range(m):
        nxt = []
        for hist, prob, laws in layer:
            p = law(hist, seed)
            assert sum(p.values()) == 1
            for x,px in p.items():
                nxt.append((hist+(x,),prob*px,laws+(p,)))
        layer=nxt
    assert sum(p for _,p,_ in layer)==1
    return layer


def run():
    stats=Counter()
    sets=[s for s in subsets(tuple(range(7))) if b3(s)]
    for seed in range(4):
        m=4
        rows=paths(seed,m)
        masks=list(subsets(tuple(range(m))))
        # An independent accumulation over terminal paths computes E Z and tail probabilities.
        unions={t:set() for t in (2,4,8,16,64,256,1024,4096)}
        for s in sets:
            for I in masks:
                vals=[]
                for j,(hist,prob,laws) in enumerate(rows):
                    qs=[sum((laws[i].get(x,F(0)) for x in s),F(0)) for i in I]
                    hit=all(hist[i] in s for i in I)
                    if any(q==0 for q in qs):
                        assert not hit
                        stats['zero_hit_exclusions']+=1
                    if hit:
                        z=F(1)
                        for q in qs: z/=q
                        stats['positive_hit_paths']+=1
                        if len({hist[i] for i in I})<len(I): stats['repeated_hit_paths']+=1
                    else: z=F(0)
                    vals.append((j,prob,z))
                assert sum(p*z for _,p,z in vals)<=1
                stats['likelihood_expectations']+=1
                for t in unions:
                    selected=[(j,p) for j,p,z in vals if z>=t]
                    tail=sum(p for _,p in selected)
                    assert tail*t<=1
                    stats['fixed_tail_checks']+=1
                    if tail: stats['positive_tail_checks']+=1
                    unions[t].update(j for j,_ in selected)
        for t,ids in unions.items():
            p=sum(rows[j][1] for j in ids)
            assert p*t<=len(sets)*len(masks)
            stats['adaptive_union_checks']+=1
    allsets=[s for s in subsets(tuple(range(13))) if b3(s)]
    for s in allsets:
        for l in range(1,14):
            for a in range(-2,15-l):
                u=tuple(x for x in s if a<=x<a+l)
                sums={sum(t) for t in combinations_with_replacement(u,3)}
                assert len(sums)==len(u)*(len(u)+1)*(len(u)+2)//6
                assert len(sums)<=3*l-2
                assert len(u)**3<=18*l
                stats['local_b3_interval_checks']+=1
    # Nonuniform rational mixture of two uniform interval laws, exact mass calculation.
    for s in allsets:
        for a,l,b,r in ((0,4,5,7),(1,6,0,13),(2,2,3,9),(0,1,11,2)):
            for w in (F(1,4),F(2,3),F(1,2)):
                p={x:w*F(a<=x<a+l,l)+(1-w)*F(b<=x<b+r,r) for x in range(13)}
                assert sum(p.values())==1
                lhs=sum(p[x] for x in s)
                rhs=w*F(sum(a<=x<a+l for x in s),l)+(1-w)*F(sum(b<=x<b+r for x in s),r)
                assert lhs==rhs
                # Rational upper bound using integer cube ceiling (continuous bound proved in text).
                c=lambda L:next(v for v in range(1,100) if v**3>=18*L)
                assert lhs<=w*F(c(l),l)+(1-w)*F(c(r),r)
                stats['mixture_checks']+=1
    assert stats['zero_hit_exclusions'] and stats['positive_tail_checks'] and stats['repeated_hit_paths']
    print(dict(stats))

if __name__=='__main__': run()
