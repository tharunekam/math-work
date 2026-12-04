"""Enumerate complete directed carry graph for equal adjacent differences on a translated three-grid."""
import hashlib
import json
from pathlib import Path


def rotate(s,i):
    return s[i:]+s[:i]


def graph():
    vertices=set()
    edges={}
    # x in [i/300,(i+1)/300); the three 2-digit prefixes are constant in the cell.
    for i in range(300):
        nums=[((2*i+1+200*j)%600)//6 for j in range(3)]
        a=tuple(b//10 for b in nums)
        b=tuple(b%10 for b in nums)
        vertices.update((a,b))
        ds={abs(v-w) for v,w in zip(a,b)}
        if len(ds)==1:edges.setdefault(a,set()).add(b)
    return vertices,edges


def reach(x,edges):
    seen={x}
    pending=[x]
    while pending:
        n=pending.pop()
        additions=edges.get(n,set())-seen
        seen.update(additions)
        pending.extend(additions)
    return seen


def main():
    vertices,edges=graph()
    targets={x:reach(x,edges) for x in vertices}
    components={frozenset(y for y in targets[x] if x in targets[y]) for x in vertices}
    cyclic=[c for c in components if len(c)>1 or next(iter(c)) in edges.get(next(iter(c)),set())]
    standard={(i,i+3,i+6) for i in range(4)}
    expected={frozenset(rotate(s,i) for s in standard) for i in range(3)}
    assert set(cyclic)==expected
    assert all(all(c<=edges.get(s,set()) for s in c) for c in cyclic)
    assert all(all(rotate(s,j) not in c for s in c for j in (1,2)) for c in cyclic)
    return dict(phase_cells=300,total_states=len(vertices),total_directed_edges=sum(map(len,edges.values())),
                total_sccs=len(components),cyclic_sccs=[sorted(c) for c in sorted(cyclic,key=lambda group:min(group))],
                nontrivial_rotates_disjoint=True,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':print(json.dumps(main(),indent=2))
