"""Exact edgewise transport and rational dual certificates for the degree-law LP."""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, isqrt
import json

from pole_tournaments import is_acyclic, local_links, orientation_from_mask, parity, vertices


def primal_dual(n):
    N = n+1
    C = n*(n+1)//2
    b = (1 + isqrt(1+4*C))//2
    a = N-b
    assert a >= 1 and b*(b-1) <= C <= b*(b+1)
    mu = [Q(int(a <= k < b), b) for k in range(n+1)]
    mu[b] += Q(a,b)
    optimum = 2*n+1 - b - Q(C,b)
    assert sum(mu) == 1 and sum(i*m for i,m in enumerate(mu)) == optimum
    # The k-to-k+1 increment gives all tail slacks in linear time.
    tails = [Q(0)]*(n+2)
    for k in range(n, -1, -1):
        tails[k] = tails[k+1]+mu[k]
    slack = Q(0)
    for k in range(1,n+1):
        slack += (k-1)*mu[k-1] - tails[N-(k-1)]
        assert slack >= 0
        if k <= b:
            assert slack == 0
    if n == 1:
        assert optimum == 1
        return optimum, a, b, Q(1)
    phi = [Q(0)]*(n+1)
    phi[a] = Q(C-b*(b-1), a*b)
    for k in range(a+1,b+1):
        phi[k] = phi[k-1] + Q(C-k*(k-1), k*(k-1)*(N-k))
    assert phi[b] == 1
    for k in range(b+1,n+1):
        phi[k] = Q(1)
    assert all(v <= w for v,w in zip(phi,phi[1:]))
    upper_tail = Q(0)
    for d in range(n+1):
        if d:
            upper_tail += phi[N-d]
        g = d - d*phi[d] + upper_tail
        assert g <= optimum
        if d >= a:
            assert g == optimum
    largest_step = max(v-u for u,v in zip(phi,phi[1:]))
    assert n*largest_step <= 8
    return optimum, a, b, largest_step


def total_order(n, out):
    incoming = [n - v.bit_count() for v in out]
    stack = [x for x,d in enumerate(incoming) if d == 0]
    order = {}
    while stack:
        x = stack.pop()
        order[x] = len(order)
        for i in range(n):
            if out[x] & (1 << i):
                y = x ^ (1 << i)
                incoming[y] -= 1
                if not incoming[y]:
                    stack.append(y)
    assert len(order) == 1 << n
    return order


def graph_replay(n):
    full = (1 << n)-1
    cap, _, _, _ = primal_dual(n)
    counted = edge_ranks = shore_tails = peak_edges = 0
    for mask in range(1 << (n * (1 << (n-1)))):
        out = orientation_from_mask(n, mask)
        if not is_acyclic(out, 0, full) or not local_links(n, out, True):
            continue
        counted += 1
        order = total_order(n, out)
        rows = [bits ^ (full if parity(x) else 0) for x,bits in enumerate(out)]
        degrees = [bits.bit_count() for bits in rows]
        edges = sum(degrees)//2
        assert Q(edges, 1 << (n-1)) <= cap
        peak_edges = max(edges,peak_edges)
        for shore in (0,1):
            roots = [x for x in vertices(n) if parity(x) == shore]
            for x in roots:
                neighbors = sorted((x ^ (1 << i) for i in range(n)),
                                   key=order.__getitem__,reverse=bool(shore))
                for rank,y in enumerate(neighbors,1):
                    retained = bool(rows[x] & (x ^ y))
                    assert retained == (rank > n-degrees[x])
                    if retained:
                        assert degrees[y] <= rank
                        edge_ranks += 1
            for k in range(1,n+1):
                actual = sum(d for y,d in enumerate(degrees) if parity(y) != shore and d >= k)
                bound = sum(min(degrees[x], n+1-k) for x in roots)
                assert actual <= bound
                shore_tails += 1
    return dict(acyclic_square_free=counted, oriented_edge_ranks=edge_ranks,
                shore_tail_checks=shore_tails, actual_peak_edges=peak_edges)


def feedback(axes, arcs):
    return min(sum(order.index(j) > order.index(i) for j,i in arcs)
               for order in permutations(axes))


def local_replay(n):
    full = (1 << n)-1
    caps = {k:primal_dual(k) for k in range(1,n+1)}
    counts = dict(square_free=0, root_links=0, tail_transports=0,
                  mask_feedback_counts=0, sampled_cycle_bounds=0)
    for mask in range(1 << (n * (1 << (n-1)))):
        out = orientation_from_mask(n, mask)
        if not local_links(n, out, False):
            continue
        counts["square_free"] += 1
        rows = [bits ^ (full if parity(x) else 0) for x,bits in enumerate(out)]
        degrees = [v.bit_count() for v in rows]
        density = Q(sum(degrees), (1 << n)*n)
        total_back = 0
        cyclic = [0]*(n+1)
        for x, row in enumerate(rows):
            axes = [i for i in range(n) if row & (1 << i)]
            arcs = {(j,i) for i in axes for j in axes if i != j and
                    rows[x ^ (1 << i)] & (1 << j)}
            assert not any((i,j) in arcs for j,i in arcs)
            back = feedback(axes, arcs)
            total_back += back
            counts["root_links"] += 1
            for k in range(1,n+1):
                left = sum(degrees[x ^ (1 << i)] >= k for i in axes)
                assert left <= min(len(axes), n+1-k) + back
                counts["tail_transports"] += 1
                for chosen in combinations(range(n), k):
                    subset = [i for i in axes if i in chosen]
                    local_arcs = {(j,i) for j,i in arcs if j in chosen and i in chosen}
                    local_back = feedback(subset, local_arcs)
                    assert 4*local_back <= k*(k-1)
                    cyclic[k] += (local_back > 0)
                    counts["mask_feedback_counts"] += 1
        cap,_,_,step = caps[n]
        assert density <= cap/n + step*Q(total_back, n*(1 << n))
        for k in range(2,n+1):
            cap,_,_,step = caps[k]
            prob = Q(cyclic[k], (1 << n)*comb(n,k))
            assert prob*(k-1)*step >= 4*max(0,density-cap/k)
            counts["sampled_cycle_bounds"] += 1
    return counts


def main():
    graph_checks = {n:graph_replay(n) for n in range(1,4)}
    local_checks = {n:local_replay(n) for n in range(1,4)}
    selected = {}
    total = 0
    for n in range(1,257):
        cap,a,b,_ = primal_dual(n)
        total += n
        if n in (1,2,3,4,5,6,8,16,32,64,128,256):
            selected[n] = dict(minimum_support=a, maximum_support=b, mean_cap=str(cap))
    print(json.dumps(dict(graph_checks=graph_checks, local_checks=local_checks, rational_lps=256,
                          exact_tail_constraints=total, selected_caps=selected),indent=2))


if __name__ == "__main__":
    main()
