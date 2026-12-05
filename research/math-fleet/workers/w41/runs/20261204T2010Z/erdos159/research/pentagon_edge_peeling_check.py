"""Replay pentagon edge peeling and charge bounds in several finite C4-free graphs."""
from collections import Counter
from itertools import combinations
import json

from c4_only_pentagon_check import c4_free, polarity
from pentagon_depth_check import edges_of, generalized_petersen, graph, independence_function


def pentagons(adjacency):
    found = set()
    for start in range(len(adjacency)):
        def extend(path):
            if len(path) == 5:
                if adjacency[path[-1]] >> start & 1 and path[1] < path[-1]:
                    found.add(frozenset(tuple(sorted((a,b))) for a,b in zip(path,path[1:]+[start])))
                return
            for nxt in range(start+1, len(adjacency)):
                if adjacency[path[-1]] >> nxt & 1 and nxt not in path:
                    extend(path+[nxt])
        extend([start])
    return found


def examine(adjacency, counts):
    assert c4_free(adjacency)
    n = len(adjacency)
    universe = (1 << n)-1
    edges = set(edges_of(adjacency, universe))
    cycles = pentagons(adjacency)
    degree = [row.bit_count() for row in adjacency]
    d = min(degree, default=0)
    a = independence_function(adjacency)(universe)
    if d >= 3:
        assert len(edges)*d*(d-2)**2 <= (a-1)*(2*len(edges)*(d-2) + 5*len(cycles))
    maxload = max((sum(edge in cycle for cycle in cycles) for edge in edges), default=0)
    kappa = 0
    for target in range(1, maxload+2):
        remaining = set(edges)
        live = set(cycles)
        order = {}
        while True:
            loads = Counter(edge for cycle in live for edge in cycle)
            low = next((e for e in sorted(remaining) if loads[e]<target), None)
            if low is None:
                break
            order[low]=len(order)
            live = {cycle for cycle in live if low not in cycle}
            remaining.remove(low)
        assert live == {cycle for cycle in cycles if cycle <= remaining}
        assert len(cycles)-len(live) <= (target-1)*len(order)
        if remaining:
            kappa = target
            vertices = {x for edge in remaining for x in edge}
            assert len(vertices) >= target+4
            deg = Counter(v for edge in remaining for v in edge)
            for u,v in remaining:
                assert target <= (deg[u]-1)*(deg[v]-1)
        # Every deleted pentagon has a unique first deleted edge.
        charges = Counter(min((e for e in cycle if e in order), key=order.get)
                          for cycle in cycles-live)
        assert all(count < target for count in charges.values())
        counts["threshold_runs"] += 1
        counts["destroyed_cycles_charged"] += sum(charges.values())
        if remaining and order:
            counts["partial_nonempty_cores"] += 1
    assert len(cycles) <= kappa*len(edges)
    counts["graphs"] += 1
    return dict(n=n, edges=len(edges), pentagons=len(cycles), minimum_degree=d,
                independence=a, maximum_load=maxload, largest_minimum_load=kappa)


def glued(adjacency, shared_edge, copies):
    old = list(edges_of(adjacency,(1<<len(adjacency))-1))
    u,v=shared_edge
    for i in range(copies):
        x=len(adjacency)+3*i
        old.extend([(v,x),(x,x+1),(x+1,x+2),(x+2,u)])
    return graph(len(adjacency)+3*copies,old)


def main():
    counts=Counter()
    for n in range(6):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            adj=graph(n,(edge for i,edge in enumerate(pairs) if mask>>i&1))
            if c4_free(adj):
                examine(adj,counts)
    examples={}
    seed=generalized_petersen(5,2)
    for name,adj in [("Petersen",seed),("Petersen_with_satellites",glued(seed,(0,1),4)),
                     ("common_edge",glued(graph(2,[(0,1)]),(0,1),6)),
                     ("polarity_3",polarity(3)),("polarity_5",polarity(5))]:
        examples[name]=examine(adj,counts)
    assert examples["common_edge"]["largest_minimum_load"]==1
    assert examples["common_edge"]["maximum_load"]==6
    print(json.dumps({"counts":dict(sorted(counts.items())),"examples":examples},indent=2))


if __name__=="__main__":
    main()
