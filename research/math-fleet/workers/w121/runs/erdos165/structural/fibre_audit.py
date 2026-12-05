"""Verify exact matching/independence identity and all disjoint fibre block budgets."""
from itertools import combinations
from functools import cache
import json

from audit import adjacency, independent_sets, partitions, quotient, triangle_free
from condition_audit import indices, path_packing, trianglefree_types


def run():
    pairs = quotients = positive = 0
    for n in range(7):
        lists = {a:list(partitions(a)) for a in range(n+1)}
        for graph in trianglefree_types(n):
            sets = independent_sets(graph)
            alpha = max((mask.bit_count() for mask in sets), default=0)
            for u,v in combinations(range(n),2):
                if graph[u] >> v & 1:
                    continue
                union = graph[u] | graph[v]
                independence = max((mask & union).bit_count() for mask in sets)
                assert independence == union.bit_count()-path_packing(graph,u,v)
                pairs += 1
            @cache
            def block(mask):
                union=0
                for x in indices(mask):
                    union |= graph[x]
                return max(0,union.bit_count()-alpha)

            @cache
            def best(mask):
                if not mask:
                    return 0
                result=0
                subset=mask
                while subset:
                    if subset & (mask & -mask):
                        result=max(result,block(subset)+best(mask^subset))
                    subset=(subset-1) & mask
                return result

            for smask in range(1<<n):
                vertices=list(indices(smask))
                subgraph=adjacency(len(vertices),[(i,j) for i,j in combinations(range(len(vertices)),2)
                                                   if graph[vertices[i]] >> vertices[j]&1])
                budget=sum((graph[x] & smask).bit_count() for x in range(n) if not smask >> x&1)
                for part in lists[len(vertices)]:
                    image=quotient(subgraph,part)
                    if image is None or not triangle_free(image):
                        continue
                    fibres=[0]*len(image)
                    for x,label in zip(vertices,part):
                        fibres[label] |= 1<<x
                    excess=sum(best(fibre) for fibre in fibres)
                    assert excess<=budget
                    positive+=bool(excess)
                    quotients+=1
    return {'nonadjacent_pairs':pairs,'trianglefree_quotients':quotients,'positive_excess_budget':positive}

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
