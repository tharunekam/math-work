"""Bounded exact-model search for positive total D in a joint lex normal form.

The mathematical model is integral in edges/wedges/links and continuous
in certificate flows. Solver-only infeasibility is never a proof.
"""
from pathlib import Path
from itertools import combinations
from datetime import datetime, timezone
import hashlib
import json
import sys
import time
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
from direction_flow_search import metrics, direction_optimum, star_optimum
from verify_direction_witnesses import graph_check
from verify_direction_flow_certificate import verify

ROOT = Path(__file__).resolve().parent


def solve(n, seconds):
    N = 1 << n
    M = N//2
    pairs = list(combinations(range(n), 2))
    edges = [(v, v^(1<<i)) for v in range(N) for i in range(n) if not (v >> i) & 1]
    ei = {e: k for k, e in enumerate(edges)}
    def edge(v, i):
        return ei[tuple(sorted((v, v^(1<<i))))]
    wedges = [(v, i, j) for v in range(N) for i, j in pairs]
    wi = {w: len(edges)+k for k, w in enumerate(wedges)}
    def wedge(v, i, j):
        return wi[v, min(i, j), max(i, j)]
    link_data = []
    for i in range(n):
        for v in range(N):
            if (v >> i) & 1 or v.bit_count() % 2:
                continue
            for j in range(n):
                if j != i:
                    link_data.append((i, v, v^(1<<j), edge(v, j), edge(v^(1<<i), j)))
    link_base = len(edges)+len(wedges)
    flow_base = link_base+len(link_data)
    count = flow_base+len(link_data)
    B = (2*n-1)*M+1
    infinity = B*M
    lower_bounds = np.zeros(count)
    upper_bounds = np.ones(count)
    upper_bounds[flow_base:] = infinity
    integrality = np.ones(count)
    integrality[flow_base:] = 0

    rows, cols, values, lower, upper = [], [], [], [], []
    def row(coeff, lo=-np.inf, hi=np.inf):
        k = len(lower)
        for j, c in coeff.items():
            if c:
                rows.append(k); cols.append(j); values.append(c)
        lower.append(lo); upper.append(hi)
    def add(coeff, key, amount):
        coeff[key] = coeff.get(key, 0)+amount

    for v, i, j in wedges:
        z = wedge(v, i, j)
        a, b = edge(v, i), edge(v, j)
        row({z: 1, a: -1}, hi=0)
        row({z: 1, b: -1}, hi=0)
        row({z: 1, a: -1, b: -1}, lo=-1)
    for i, j in pairs:
        for v in range(N):
            if v & ((1 << i) | (1 << j)):
                continue
            row({e: 1 for e in [edge(v, i), edge(v, j), edge(v^(1<<i), j), edge(v^(1<<j), i)]}, hi=3)
    for e in [edge(0, 0), edge(0, 1), edge(1, 1), edge(2, 0)]:
        row({e: 1}, hi=0)
    row({e: 1 for e in range(len(edges))}, lo=n*N//4+1)
    positive = {e: -2 for e in range(len(edges))}
    for v in range(N):
        if not v & 1:
            add(positive, edge(v, 0), 4-2*n)
        for j in range(1, n):
            add(positive, wedge(v, 0, j), 2)
    # Total D = number_of_faces - (n-1)*m + sum of all adjacent wedges.
    positive_D = {e: -(n-1) for e in range(len(edges))}
    for z in wi.values():
        positive_D[z] = 1
    row(positive_D, lo=1-(n*(n-1)//2)*(N//4))

    # Exact single-star lexicographic inequalities, with the same
    # already audited expansion as the existing min-variance model.
    A = 4*n*n+1
    relax = A*n+4*n*n
    for v in range(N):
        for take in range(1 << n):
            k = take.bit_count()
            coeff = {edge(v, i): A-2 for i in range(n)}
            for i in range(n):
                if (take >> i) & 1:
                    for j in range(n):
                        if j != i:
                            add(coeff, edge(v^(1<<i), j), 2)
            for i, j in pairs:
                add(coeff, wedge(v, i, j), -2)
            for i in range(n):
                for j in range(n):
                    if j != i:
                        add(coeff, wedge(v^(1<<i), i, j), -2)
            for i, j in pairs:
                if (take >> i) & 1 and (take >> j) & 1:
                    add(coeff, wedge(v^(1<<i)^(1<<j), i, j), relax)
            row(coeff, lo=A*k-k*k-k)

    incident = {(i, v): [] for i in range(n) for v in range(N) if not (v >> i) & 1}
    flow_by_direction = [[] for _ in range(n)]
    for k, (i, v, u, a, b) in enumerate(link_data):
        ell, f = link_base+k, flow_base+k
        row({ell: 1, a: -1}, hi=0)
        row({ell: 1, b: -1}, hi=0)
        row({ell: 1, a: -1, b: -1}, lo=-1)
        row({f: 1, ell: -infinity}, hi=0)
        incident[i, v].append(f)
        incident[i, u].append(f)
        flow_by_direction[i].append(f)
    for (i, v), fs in incident.items():
        coeff = {f: 1 for f in fs}
        for j in range(n):
            if j != i:
                add(coeff, edge(v, j), 1)
                add(coeff, edge(v^(1<<i), j), 1)
        row(coeff, hi=B-1)
    for i in range(n):
        coeff = {f: 1 for f in flow_by_direction[i]}
        for e in range(len(edges)):
            add(coeff, e, 2)
        for v in range(N):
            if not (v >> i) & 1:
                add(coeff, edge(v, i), B-3)
            for j in range(n):
                if j != i:
                    add(coeff, wedge(v, i, j), -1)
        row(coeff, lo=(B-1)*M, hi=(B-1)*M)

    matrix = coo_matrix((np.asarray(values, dtype=float), (rows, cols)),
                        shape=(len(lower), count)).tocsc()
    objective = np.zeros(count)
    objective[:len(edges)] = -1
    start = time.monotonic()
    result = milp(objective, integrality=integrality,
                  bounds=Bounds(lower_bounds, upper_bounds),
                  constraints=LinearConstraint(matrix, lower, upper),
                  options={'time_limit': seconds})
    receipt = {'n': n, 'status_code': int(result.status), 'message': result.message,
               'time_limit_seconds': seconds, 'seconds': time.monotonic()-start,
               'variables': count, 'binary_variables': flow_base,
               'continuous_flow_variables': len(link_data), 'constraints': len(lower),
               'matrix_nonzeros': len(values), 'B': B, 'flow_link_bound': infinity,
               'target': 'D>=1, edge count strictly above half', 'objective': result.fun, 'mip_gap': getattr(result, 'mip_gap', None),
               'scope': 'Exact finite model; solver-only infeasibility/timeouts are not mathematical exclusions.'}
    if result.x is not None:
        chosen = [edges[e] for e in range(len(edges)) if result.x[e] > 0.5]
        graph_check(n, chosen)
        stars = [0] * N
        for a, b in chosen:
            stars[a] |= a ^ b
            stars[b] |= a ^ b
        certificates = [direction_optimum(stars, i, include_flow=True) for i in range(n)]
        for c in certificates:
            verify(n, chosen, c)
            assert c['current_cardinality'] == c['maximum_cardinality']
            assert c['current_weight'] == c['minimum_weight']
        for v in range(N):
            best, current = star_optimum(stars, v)
            assert best[:2] == current
        from direction_targeted_qi import qvalue
        terms = [qvalue(stars, i) for i in range(n)]
        assert metrics(stars)['D'] >= 1
        witness = {'summary': metrics(stars), 'edges': chosen, 'directional_terms': terms,
                   'all_stars_lex_optimal': True, 'all_directions_lex_optimal': True,
                   'direction_certificates': certificates}
        (ROOT/f'joint-flow-milp-q{n}-positive-D.json').write_text(json.dumps(witness, indent=2)+'\n')
        receipt['independently_verified_witness'] = witness['summary']
        receipt['directional_terms'] = terms
    receipt['checked_at_utc'] = datetime.now(timezone.utc).isoformat()
    receipt['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/f'joint-flow-milp-q{n}-total-D-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2), flush=True)


if __name__ == '__main__':
    solve(int(sys.argv[1]), float(sys.argv[2]))
