"""Verify the occupancy proof by integer partition and count explicit labelled lifts."""
from collections import Counter
from itertools import combinations
from math import comb,prod
import json


def partitions(n,largest=None):
    if n==0:
        yield ()
        return
    for first in range(1,min(n,largest or n)+1):
        for tail in partitions(n-first,first):
            yield (first,)+tail


def pattern(k,r,mode):
    largest_pairs=(r-2)//2
    counts=Counter()
    for p in partitions(k):
        colours=tuple(i for i,n in enumerate(p) for _ in range(n))
        if len(p)==1:
            counts['fibre']+=1
            continue
        required={}
        obstruction=False
        pair_graph=set()
        for ix in combinations(range(k),r):
            mult=Counter(colours[i] for i in ix)
            if len(mult)==1:continue
            ds=tuple(sorted(i for i,d in mult.items() if d==2))
            singles=tuple(sorted(i for i,d in mult.items() if d==1))
            if max(mult.values())>2:
                obstruction=True
                break
            if mode=='quartic' and len(ds)==2:
                pair_graph.add(ds)
            elif len(ds)>largest_pairs:
                obstruction=True
                break
            else:
                required.setdefault(ds,set()).add(singles)
        if obstruction:
            counts['forbidden_shape']+=1
            continue
        ds=tuple(i for i,n in enumerate(p) if n==2)
        singles=tuple(i for i,n in enumerate(p) if n==1)
        if mode=='quartic' and len(ds)>=3:
            assert set(combinations(ds[:3],2))<=pair_graph
            counts['triangle_in_P']+=1
        elif mode=='quartic' and len(ds)==2:
            graph=pair_graph|set.union(*(v for s,v in required.items() if len(s)==1))
            assert set(combinations(range(len(p)),2))<=graph
            assert len(p)==k-2
            counts['clique_in_G_from_two_pairs']+=1
        else:
            rank=r-2*len(ds)
            assert len(singles)==k-2*len(ds) and rank>=2
            assert set(combinations(singles,rank))<=required[ds]
            counts['clique_in_link']+=1
    return dict(counts)


def family(vertices,rank,clique,seed):
    es={e for e in combinations(vertices,rank) if (sum(e)+sum((i+1)*z for i,z in enumerate(e))+seed)%5!=0}
    for s in combinations(vertices,clique):
        sub=tuple(combinations(s,rank))
        if all(e in es for e in sub):es.remove(sub[-1])
    return es


def labelled(n,t,r,k,mode):
    points=tuple(range(n))
    links={}
    for j in range((r-2)//2+1):
        for d in combinations(points,j):
            links[d]=family([v for v in points if v not in d],r-2*j,k-2*j,7*sum(d)+j)
    fibres=[family(range(t),r,k,i+1) for i in points]
    graph=family(points,2,k-2,3)
    pairs={e for e in graph if e[0]%2!=e[1]%2}
    accepted=set()
    for e in combinations(range(n*t),r):
        mult=Counter(v//t for v in e)
        if len(mult)==1:
            admit=tuple(v%t for v in e) in fibres[e[0]//t]
        elif max(mult.values())>2:
            admit=False
        else:
            d=tuple(i for i,q in mult.items() if q==2)
            singles=tuple(i for i,q in mult.items() if q==1)
            if mode=='quartic' and len(d)==2:admit=d in pairs
            elif mode=='quartic' and len(d)==1:admit=singles in graph
            else:admit=singles in links.get(d,())
        if admit:accepted.add(e)
    predicted=sum(map(len,fibres))
    if mode=='quartic':
        predicted+=t**4*len(links[()])+comb(t,2)*t*t*(n-2)*len(graph)+comb(t,2)**2*len(pairs)
    else:
        predicted+=sum(comb(t,2)**len(d)*t**(r-2*len(d))*len(es) for d,es in links.items())
    assert len(accepted)==predicted
    for s in combinations(range(n*t),k):
        assert any(e not in accepted for e in combinations(s,r))
    return [n,t,r,k,mode,predicted,comb(n*t,k)]


if __name__=='__main__':
    tests={f'{k},{r},ordinary':pattern(k,r,'ordinary') for k in range(5,13) for r in range(4,k)}
    tests.update({f'{k},4,quartic':pattern(k,4,'quartic') for k in range(5,13)})
    rows=[labelled(*args) for args in [(6,3,4,5,'quartic'),(6,3,4,6,'quartic'),
        (4,5,4,5,'quartic'),(6,2,5,6,'ordinary'),(5,3,6,7,'ordinary'),
        (7,2,7,8,'ordinary'),(6,2,8,9,'ordinary')]]
    print(json.dumps({'partitions':tests,'finite_examples':rows},indent=2))
