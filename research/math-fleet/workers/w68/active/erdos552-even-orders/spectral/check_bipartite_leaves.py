"""Check the signed neighbor counts and enumerate eligible band orders."""
import json
from itertools import combinations
from math import isqrt

from check_sixth_moment import graph, projective_plane_incidence_3


def check_bipartite_leave(adj):
    n = len(adj)
    k, = {len(row) for row in adj}
    leave = graph(n, [(u, v) for u, v in combinations(range(n), 2) if not adj[u] & adj[v]])
    assert max(len(adj[u] & adj[v]) for u, v in combinations(range(n), 2)) <= 1
    r = n - 1 - k * (k - 1)
    assert r > 0 and all(len(row) == r for row in leave)
    sign = {0: 1}
    todo = [0]
    while todo:
        u = todo.pop()
        for v in leave[u]:
            if v not in sign:
                sign[v] = -sign[u]
                todo.append(v)
            assert sign[v] == -sign[u]
    assert len(sign) == n and sum(sign.values()) == 0
    theta, = {sign[u] * sum(sign[v] for v in adj[u]) for u in range(n)}
    a, b = (k + theta) // 2, (k - theta) // 2
    assert theta % 2 == k % 2 and abs(theta) <= k
    assert theta**2 == k - 1 + r and n == (k - 1)**2 + 1 + theta**2
    assert n % 4 == 2 and n // 2 - 1 == a * (a - 1) + b * (b - 1)
    return dict(n=n, k=k, r=r, theta=theta, own_part=a, opposite_part=b)


def candidates(k, c):
    lo, hi = (k + c + 1)**2, (k + c + 3)**2
    offset = (k - 1)**2 + 1
    square_test = [n for n in range(lo, hi) if isqrt(n - offset)**2 == n - offset
                   and isqrt(n - offset) <= k and isqrt(n - offset) % 2 == k % 2]
    direct = [offset + t*t for t in range(k % 2, k + 1, 2) if lo <= offset + t*t < hi]
    assert square_test == direct and all(n % 4 == 2 for n in direct)
    assert (lo - offset, hi - offset) == (2*(c+2)*k + (c+1)**2 - 2,
                                          2*(c+4)*k + (c+3)**2 - 2)
    return dict(k=k, c=c, band_size=hi-lo, possible_orders=direct)


def main():
    rows = [candidates(k, c) for c in (0, 1, 5) for k in (4, 20, 100, 256)]
    useful = [candidates(4, 0), candidates(100, 1)]
    assert 26 in useful[0]["possible_orders"]
    print(json.dumps({"examples": {"six_cycle": check_bipartite_leave(
        graph(6, [(i, (i+1) % 6) for i in range(6)])),
        "projective_plane_incidence_3": check_bipartite_leave(projective_plane_incidence_3())},
        "sample_bands": rows}, indent=2))


if __name__ == "__main__":
    main()

