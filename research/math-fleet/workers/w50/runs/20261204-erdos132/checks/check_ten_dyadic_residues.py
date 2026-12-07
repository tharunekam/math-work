"""Classify ten labelled marked sites after reduction into the two quadratic spaces over F3."""
import json
from itertools import combinations


def coordinates(code):
    return tuple((code // (3**j)) % 3 for j in range(4))


def tables(sign):
    points = [coordinates(i) for i in range(81)]
    return [[sum((x[j]-y[j])**2 * (sign if j == 3 else 1)
                 for j in range(4)) % 3 for y in points] for x in points]


def bipartition(positions, adjacent):
    """Give the complete-bipartite component after discarding its isolated vertices."""
    active = [a for a in positions if any(adjacent(a,b) for b in positions)]
    if not active:
        return [], []
    base = active[0]
    first = [a for a in active if not adjacent(base,a)]
    second = [a for a in active if adjacent(base,a)]
    if any(adjacent(a,b) != ((a in first) != (b in first))
           for a,b in combinations(active,2)):
        return None
    return first, second


def enumerate_form(sign, target=10):
    norm = tables(sign)
    initial = [i for i in range(2,81) if norm[0][i] < 2 and norm[1][i] < 2]
    visited = [0]*(target+1)
    rejected = 0
    passed = 0
    counterexamples = []

    def tests(sites):
        vertices = range(len(sites))
        def red(a,b):
            return norm[sites[a]][sites[b]] == 1
        for a,b in combinations(vertices,2):
            common = [t for t in vertices if t != a and t != b and red(a,t) and red(b,t)]
            if red(a,b) and any(red(u,v) for u,v in combinations(common,2)):
                return False
            if any(not red(i,j) and not red(i,k) and not red(j,k)
                   for i,j,k in combinations(common,3)):
                return False
            if not red(a,b):
                frozen = [t for t in vertices if t != a and t != b and not red(a,t) and not red(b,t)]
                if bipartition(frozen,red) is None:
                    return False
        return True

    def visit(sites, remaining):
        nonlocal rejected, passed
        count = len(sites)
        visited[count] += 1
        if not tests(sites):
            rejected += 1
            return
        if count == target:
            passed += 1
            parts = bipartition(range(count),lambda a,b: norm[sites[a]][sites[b]] == 1)
            if parts is not None:
                sizes = sorted(map(len,parts))
                if sizes == [0,0] or sizes[0] == 1 or sizes == [2,2]:
                    return
            counterexamples.append(sites)
            return
        if count + 2*len(remaining) < target:
            return
        for i, site in enumerate(remaining):
            compatible = [t for t in remaining[i+1:] if norm[site][t] != 2]
            visit(sites+[site], compatible)
            if count+2 <= target:
                visit(sites+[site,site], compatible)

    for copies_zero in (1,2):
        for copies_one in (1,2):
            visit([0]*copies_zero+[1]*copies_one, initial)
    return {"last_diagonal":sign, "target":target, "visited_by_size":visited,
            "failed_hereditary_test":rejected, "passed_all_tests":passed,
            "counterexamples":counterexamples}


if __name__ == "__main__":
    results = [enumerate_form(sign) for sign in (-1,1)]
    assert all(not row["counterexamples"] for row in results)
    print(json.dumps(results,indent=2))
