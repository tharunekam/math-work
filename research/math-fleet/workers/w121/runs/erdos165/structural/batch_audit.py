"""Check every independent batch in small regular triangle-free graphs, exactly."""
from fractions import Fraction
from itertools import combinations
import json

from audit import adjacency, independent_sets, score
from condition_audit import indices, trianglefree_types


def check(graph):
    n=len(graph)
    d=graph[0].bit_count()
    assert d and all(neighbors.bit_count()==d for neighbors in graph)
    L=max((graph[u]&graph[v]).bit_count() for u,v in combinations(range(n),2))
    delta=lambda j:score(j-1)-score(j)
    counts={'batches':0,'small_codegree_regime':0,'nonzero_gain':0}
    for S in independent_sets(graph):
        J=0
        for s in indices(S):
            J |= graph[s]
        assert not (S & J)
        R=((1<<n)-1) ^ (S|J)
        r=S.bit_count()
        h=r*d-J.bit_count()
        internal=sum((graph[x]&J).bit_count() for x in indices(J))//2
        c=[(graph[x]&J).bit_count() for x in indices(R)]
        cmax=max(c,default=0)
        assert sum(c)==r*d*(d-1)-d*h-2*internal
        assert h<=L*r*(r-1)//2
        assert internal<=d*L*r*(r-1)//2
        assert cmax<=r*L
        gain=r+sum((score(d-a) for a in c),Fraction(0))-n*score(d)
        rem=sum((score(d-a)-score(d)-a*delta(d) for a in c),Fraction(0))
        assert gain==h*(score(d)-d*delta(d))-2*internal*delta(d)+rem
        curvature=max((abs(delta(j-1)-delta(j)) for j in range(max(2,d-cmax+2),d+1)),default=0)
        assert abs(rem)<=curvature*sum(a*(a-1)//2 for a in c)
        counts['batches']+=1
        counts['small_codegree_regime']+=2*r*L<=d
        counts['nonzero_gain']+=bool(gain)
    return {'n':n,'d':d,'max_codegree':L,**counts}


def run():
    results=[]
    for n in range(2,7):
        for graph in trianglefree_types(n):
            if graph[0] and len({mask.bit_count() for mask in graph})==1:
                results.append(check(graph))
    vertices=list(combinations(range(5),2))
    petersen=adjacency(10,[(i,j) for i,j in combinations(range(10),2) if not set(vertices[i])&set(vertices[j])])
    # The incidence graph of the Fano plane, using its cyclic difference set.
    heawood=adjacency(14,[(point,7+line) for line in range(7) for point in [(line+a)%7 for a in [0,1,3]]])
    cube=adjacency(16,[(u,v) for u,v in combinations(range(16),2) if (u^v).bit_count()==1])
    examples={name:check(graph) for name,graph in [('Petersen',petersen),('Heawood',heawood),('Q4',cube)]}
    return {'small_regular_graphs':len(results),'small_graph_selections':sum(r['batches'] for r in results),
            'examples':examples,'total_selections':sum(r['batches'] for r in [*results,*examples.values()])}


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
