"""Check the bounded exceptional neighborhoods of a hypothetical tangent graph."""
from itertools import combinations
import json


def audit():
    checked = []
    for n in range(5):
        vertices = tuple(range(n))
        subsets = [set(x) for k in range(2, min(4, n)+1) for x in combinations(vertices,k)]
        internal_edges = list(combinations(vertices,2))
        degree_feasible = 0
        exclusions = 0
        for chosen in range(1 << len(subsets)):
            blocks = [s for i,s in enumerate(subsets) if chosen & (1 << i)]
            if any(len(a & b) >= 2 for a,b in combinations(blocks,2)):
                continue
            sizes = [5-len(s) for s in blocks]
            external_degrees = [sum(k for s,k in zip(blocks,sizes) if v in s) for v in vertices]
            if any(d>3 for d in external_degrees):
                continue
            for edges in range(1 << len(internal_edges)):
                degrees = external_degrees.copy()
                for i,(a,b) in enumerate(internal_edges):
                    if edges >> i & 1:
                        degrees[a] += 1
                        degrees[b] += 1
                if any(d>3 for d in degrees) or sum(4-d for d in degrees)>4:
                    continue
                degree_feasible += 1
                unmatched = 72-n-sum(sizes)
                assert unmatched % 5, (n,blocks,edges)
                exclusions += 1
        checked.append(dict(exceptional_vertices=n,degree_feasible=degree_feasible,
                            ruled_out_by_vertex_count=exclusions))
    return checked


if __name__=="__main__":
    print(json.dumps(audit(),indent=2))
