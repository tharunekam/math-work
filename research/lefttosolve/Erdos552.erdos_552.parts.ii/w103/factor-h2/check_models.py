"""Check defect-one double-cover signs, and test the all-order parity witnesses."""
from itertools import combinations
import json


def base_graph(kind):
    V = list(range(16))
    def adjacent(x, y):
        a, b = divmod(x, 4)
        c, d = divmod(y, 4)
        if kind == "rook":
            return x != y and (a == c or b == d)
        return ((c-a) % 4, (d-b) % 4) in ((1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3))
    return [{y for y in V if adjacent(x, y)} for x in V]


def sign_constraints(kind):
    graph = base_graph(kind)
    edges = [(a, b) for a in range(16) for b in graph[a] if a < b]
    edges.sort()
    indices = {e: i for i, e in enumerate(edges)}
    equations = {}
    for a, b in combinations(range(16), 2):
        c, d = sorted(graph[a] & graph[b])
        cycle = [(a,c), (c,b), (b,d), (d,a)]
        edge_ids = tuple(sorted(indices[tuple(sorted(e))] for e in cycle))
        equations[edge_ids] = 1
    rows = list(equations)
    basis = {}
    obstruction = None
    for index, ids in enumerate(rows):
        x = sum(1 << i for i in ids)
        rhs, provenance = 1, 1 << index
        while x:
            bit = x.bit_length() - 1
            if bit not in basis:
                basis[bit] = x, rhs, provenance
                break
            u, r, p = basis[bit]
            x, rhs, provenance = x ^ u, rhs ^ r, provenance ^ p
        if x == 0 and rhs == 1 and obstruction is None:
            obstruction = [j for j in range(len(rows)) if provenance >> j & 1]
    report = dict(edges=len(edges), cycles=len(rows), rank=len(basis), consistent=obstruction is None)
    if obstruction is not None:
        parity = [0]*len(edges)
        for j in obstruction:
            for i in rows[j]: parity[i] ^= 1
        assert len(obstruction)%2==1 and not any(parity)
        report["odd_cycle_certificate"] = [[edges[t] for t in rows[j]] for j in obstruction]
        return report
    signs = 0
    for i in sorted(basis):
        bits, rhs, _ = basis[i]
        if ((bits & signs).bit_count() % 2) != rhs:
            signs |= 1 << i
    lifted = [set() for _ in range(32)]
    for i, (a, b) in enumerate(edges):
        t = signs >> i & 1
        for s in (0, 1):
            u, v = 2*a+s, 2*b+(s^t)
            lifted[u].add(v)
            lifted[v].add(u)
    assert all(len(v)==6 for v in lifted)
    assert all(len(lifted[a] & lifted[b]) == int(a//2 != b//2) for a,b in combinations(range(32),2))
    report["crossed_edges"] = [edges[i] for i in range(len(edges)) if signs >> i & 1]
    report["lift"] = dict(order=32, degree=6, four_cycles=0, zero_codegree_pairs=16)
    return report


def parity_model(n, k):
    assert k % 2 == 0 and n >= 3*k+3
    h = k//2
    chosen = tuple(n//3 + 1 + j for j in range(h))
    steps = frozenset(chosen) | frozenset(n-a for a in chosen)
    assert len(steps) == k and steps == {n-a for a in steps}
    assert all(n < 3*a < 2*n for a in steps)
    assert all((a+b) % n not in steps for a in steps for b in steps)
    if k >= 4:
        a, b = chosen[:2]
        square = (0, a, (a+b)%n, b)
        assert len(set(square)) == 4
        assert all((square[(i+1)%4] - square[i]) % n in steps for i in range(4))
    if n >= k*k+1:
        defect = n-1-k*(k-1)
        reached = {(a+b) % n for a in steps for b in steps}
        missing = set(range(1, n)) - reached
        assert steps <= missing and len(missing) >= defect >= k
        marked = set(steps)
        if n % 2 == 0:
            assert n//2 in missing and n//2 not in marked
            marked.add(n//2)
        for a in range(1, (n+1)//2):
            if len(marked) < defect and a in missing and a not in marked:
                marked.update((a,n-a))
        assert len(marked)==defect and marked <= missing and steps <= marked
        assert marked == {n-a for a in marked}
    return k


if __name__ == "__main__":
    checks=0
    for k in range(0, 52, 2):
        for n in range(3*k+3,3*k+80):
            parity_model(n,k)
            checks+=1
    marked_checks=0
    for k in range(4, 44, 2):
        for c in range(4):
            n=(k+c+1)**2
            for m in (n,n+1,(k+c+3)**2-1):
                parity_model(m,k)
                marked_checks+=1
    print(json.dumps(dict(marked_models=marked_checks,signs={k:sign_constraints(k) for k in ["rook","shrikhande"]}, parity_models=checks),indent=2))
