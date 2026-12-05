"""Classify the possible elementary-abelian translation structures on 27-point planes
under linear changes of coordinates, with no precomputed input."""
import itertools
import runpy
from collections import Counter
from pathlib import Path

local=runpy.run_path(str(Path(__file__).with_name('translation-plane.py')))
zero=local['ZERO']; pts=local['POINTS']; ds=set(local['DIRECTIONS'])
project=local['direction']; add=local['add']; neg=local['negative']; seeds=local['SEEDS']
lines=local['PROJECTIVE_LINES']

def norm_seed(t):
    return min(tuple(sorted(add(v,neg(w)) for v in t)) for w in t)

def rank3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3!=0

def apply(cols,x):
    return tuple(sum(v[j]*k for v,k in zip(cols,x))%3 for j in range(3))

def main():
    groups=[frozenset((project(a),project(b),project(add(a,neg(b))))) for a,b in seeds]
    short=ds-set.union(*(set(T) for T in groups))
    quadrangles={frozenset(q) for q in itertools.combinations(ds,4) if not any(len(set(q)&L)>2 for L in lines)}
    assert len(quadrangles)==234 and short in quadrangles
    # By the local partition calculation, the hosts of the three disjoint
    # triples are the three lines missing the quadrangle. Enumerate both
    # allowed partitions independently.
    hosts=[L for L in lines if not L&short]
    partitions=[ts for ts in itertools.product(*[list(map(frozenset,itertools.combinations(L,3))) for L in hosts])
                if len(set.union(*(set(T)for T in ts)))==9]
    assert len(partitions)==2
    triples_by_group={}
    for u,v in itertools.combinations(pts[1:],2):
        g=frozenset((project(u),project(v),project(add(u,neg(v)))))
        if len(g)==3:triples_by_group.setdefault(g,set()).add(norm_seed((zero,u,v)))
    systems={tuple(sorted(arms)) for p in partitions for arms in itertools.product(*(triples_by_group[g] for g in p))}
    assert len(systems)==16
    stabilizer=[]
    reached=set()
    for cols in itertools.permutations(pts[1:],3):
        if not rank3(*cols):continue
        image=frozenset(project(apply(cols,a)) for a in short)
        reached.add(image)
        if image==short:stabilizer.append(cols)
    assert reached==quadrangles and len(stabilizer)==48
    counts=[]
    while systems:
        candidate=min(systems)
        orb={tuple(sorted(norm_seed(tuple(apply(g,v) for v in t)) for t in candidate)) for g in stabilizer}
        assert orb<=systems
        # Verify the triangle closure test on this entire linear isomorphism
        # class by checking a representative, with ordinary triples on the
        # four short directions.
        blocks={frozenset(add(x,v) for v in t) for x in pts for t in candidate}
        blocks.update(frozenset((x,add(x,s),add(x,neg(s)))) for x in pts for s in short)
        joins={}
        for T in blocks:
            for a,b in itertools.combinations(sorted(T),2):
                assert (a,b) not in joins
                c,=T-{a,b}
                joins[a,b]=joins[b,a]=c
        assert len(joins)==702
        def closure(a,b):
            hull={zero,a,b}
            while True:
                new=hull|{joins[x,y] for x,y in itertools.combinations(hull,2)}
                if new==hull:return len(hull)
                hull=new
        hist=Counter(closure(a,b) for a,b in itertools.combinations(pts[1:],2))
        counts.append((len(orb),dict(sorted(hist.items()))))
        systems-=orb
    print('quadrangles',len(quadrangles),'stabilizer order',len(stabilizer),'models at a quadrangle',16)
    print('linear orbits (size at selected quadrangle, rooted hull sizes)',sorted(counts,key=lambda x:-x[0]))
if __name__=='__main__':main()
