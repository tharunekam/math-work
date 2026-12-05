"""Check cut sizes independently from explicit adjacency sets."""
from itertools import combinations
from random import Random
import json
from check_sixth_moment import graph, projective_plane_incidence_3


def certify(adj, subsets):
    n, k = len(adj), len(adj[0])
    assert all(len(nb) == k for nb in adj)
    pairs = list(combinations(range(n), 2))
    assert all(len(adj[u] & adj[v]) <= 1 for u, v in pairs)
    leave = graph(n, [(u, v) for u, v in pairs if not adj[u] & adj[v]])
    r = n - 1 - k*(k-1)
    assert all(len(nb) == r for nb in leave)
    cuts, nonsingletons, tested = [], [], 0
    for S in subsets:
        t = len(S)
        b = [len(nb & S) for nb in adj]
        boundary = sum(len(leave[v]-S) for v in S)
        assert n*n*boundary == n*(r-k+1)*t*(n-t) + sum((n*x-k*t)**2 for x in b)
        a, q = divmod(k*t, n)
        remainder = sum((x-a)*(x-a-1) for x in b)
        assert n*boundary == (r-k+1)*t*(n-t)+q*(n-q)+n*remainder
        assert remainder >= 0 and remainder % 2 == 0
        if 0 < t < n:
            cuts.append(boundary)
        if 2 <= t <= n-2:
            nonsingletons.append(boundary)
            if k >= 2 and n >= (k+1)**2:
                assert boundary > r
        tested += 1
    return {"n": n, "k": k, "r": r, "tested_subsets": tested,
            "minimum_observed_cut": min(cuts),
            "minimum_observed_nonsingleton_cut": min(nonsingletons)}


def main():
    examples = {}
    for n in (9,10,11,12):
        adj = graph(n, [(i,(i+1)%n) for i in range(n)])
        subsets = ({i for i in range(n) if (mask >> i) & 1} for mask in range(1 << n))
        examples["cycle " + str(n)] = certify(adj, subsets)
    incidence = projective_plane_incidence_3()
    n = len(incidence)
    rng = Random(552)
    subsets = [set(x) for t in range(3) for x in combinations(range(n), t)]
    subsets += [set(rng.sample(range(n),rng.randint(3,n-3))) for _ in range(1000)]
    examples["PG(2,3) incidence"] = certify(incidence, subsets)
    print(json.dumps(examples, indent=2))


if __name__ == "__main__":
    main()
