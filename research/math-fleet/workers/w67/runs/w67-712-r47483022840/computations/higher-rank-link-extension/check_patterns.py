"""Exhaust the local clique obstruction by equality type and independently count labelled lifts."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json


def partitions(n):
    """Restricted growth words, one per equivalence relation on n positions."""
    def extend(a):
        if len(a) == n:
            yield a
            return
        for i in range(2+max(a)):
            yield from extend(a+(i,))
    yield from extend((0,))


def verify_types(r,k):
    words = invalid = distinct = one_pair = 0
    for c in partitions(k):
        words += 1
        if len(set(c)) == k:
            distinct += 1
            continue
        edge_types = [tuple(c[i] for i in ix) for ix in combinations(range(k),r)]
        if any(len(set(e)) < r-1 for e in edge_types):
            invalid += 1
            continue
        dupe, = [i for i,n in Counter(c).items() if n > 1]
        companions = frozenset(c)-{dupe}
        required = {frozenset(e)-{dupe} for e in edge_types if e.count(dupe)==2}
        assert required == {frozenset(t) for t in combinations(companions,r-2)}
        assert len(companions) == k-2
        one_pair += 1
    assert (distinct,one_pair)==(1,comb(k,2))
    return {'rank':r,'clique':k,'word_types':words,'distinct':distinct,
            'single_pair_link_cliques':one_pair,'forbidden_multiplicities':invalid}


def verify_count(n,t,r,k):
    v=range(n)
    base={tuple(s) for s in combinations(v,r) if (sum(s)+s[0]*3)%5<3}
    links=[{tuple(e) for e in combinations([j for j in v if j!=i],r-2)
            if (i+sum(e)+2*e[-1])%5<2} for i in v]
    # Delete a fixed edge from each clique whenever it is still present.
    def remove_cliques(fam,vertices,target,rank):
        for s in combinations(vertices,target):
            es=list(combinations(s,rank))
            if all(e in fam for e in es):
                fam.remove(es[-1])
    remove_cliques(base,v,k,r)
    for i in v:
        remove_cliques(links[i],[j for j in v if j!=i],k-2,r-2)
    family=set()
    for e in combinations(range(n*t),r):
        colours=tuple(x//t for x in e)
        if len(set(colours))==r:
            keep = colours in base
        elif len(set(colours))==r-1:
            i=next(c for c in colours if colours.count(c)==2)
            keep=tuple(x for x in colours if x!=i) in links[i]
        else: keep=False
        if keep: family.add(e)
    assert len(family) == t**r*len(base)+comb(t,2)*t**(r-2)*sum(map(len,links))
    checks=0
    for clique in combinations(range(n*t),k):
        assert any(e not in family for e in combinations(clique,r))
        checks+=1
    return {'n':n,'clone_size':t,'rank':r,'clique':k,'ordinary_edges':len(base),
            'link_edges':sum(map(len,links)),'accepted_edges':len(family),'clique_checks':checks}


if __name__=='__main__':
    print(json.dumps({'multiplicities':[verify_types(r,k) for k in range(5,9) for r in range(4,k)],
                      'finite_lifts':[verify_count(6,t,r,k) for t in [1,2,3]
                                      for r,k in [(4,5),(4,6),(5,6)]]},indent=2))
