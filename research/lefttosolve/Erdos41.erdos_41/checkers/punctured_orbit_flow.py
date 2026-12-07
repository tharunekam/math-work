from itertools import combinations_with_replacement
import json
from math import comb


def rotation(q, r):
    for unit in range(2, q):
        if pow(unit, r, q) == 1 and all(pow(unit, k, q) != 1 for k in range(1, r)):
            return unit
    raise ValueError("prime lacks the required order")


def matching(q, r, center, unit):
    orbit_of = [None] * q
    orbits = []
    for site in range(q):
        if site == center or orbit_of[site] is not None:
            continue
        orbit = [(center + pow(unit, j, q) * (site-center)) % q for j in range(r)]
        assert len(set(orbit)) == r
        for x in orbit:
            orbit_of[x] = len(orbits)
        orbits.append(orbit)
    return orbits, orbit_of


def signed_tree_flow(edges, outside, demand):
    graph = [[] for _ in demand]
    for edge, (a, b) in enumerate(edges):
        graph[a].append((b, edge, 1))
        graph[b].append((a, edge, -1))
    parent = {outside: None}
    order = [outside]
    for v in order:
        for w, edge, sign in graph[v]:
            if w not in parent:
                parent[w] = (v, edge, sign)
                order.append(w)
    assert len(order) == len(demand)
    balance = demand.copy()
    values = [0] * len(edges)
    for w in reversed(order[1:]):
        v, edge, sign = parent[w]
        values[edge] = sign * balance[w]
        balance[v] += balance[w]
    assert balance[outside] == 0
    return values


def round_modular_flow(q, edges, demand, integer_flow, residues):
    # Residuals / q are a fractional unit-capacity flow with integral imbalances.
    lower = [(x-u)//q for x, u in zip(integer_flow, residues)]
    residual = [x-u-q*z for x, u, z in zip(integer_flow, residues, lower)]
    while any(0 < a < q for a in residual):
        graph = [[] for _ in demand]
        for edge, ((a, b), value) in enumerate(zip(edges, residual)):
            if 0 < value < q:
                graph[a].append((b, edge, 1))
                graph[b].append((a, edge, -1))
        # Integer demands exclude degree one among fractional arcs.
        assert all(len(neighbors) != 1 for neighbors in graph)
        v = next(i for i, neighbors in enumerate(graph) if neighbors)
        positions = {}
        path = []
        previous = None
        while v not in positions:
            positions[v] = len(path)
            w, edge, sign = next(step for step in graph[v] if step[1] != previous)
            path.append((edge, sign))
            previous, v = edge, w
        cycle = path[positions[v]:]
        amount = min(q-residual[e] if sign == 1 else residual[e] for e, sign in cycle)
        for edge, sign in cycle:
            residual[edge] += sign * amount
    result = [u+q*z+a for u, z, a in zip(residues, lower, residual)]
    balance = [0] * len(demand)
    for value, (a, b) in zip(result, edges):
        balance[a] -= value
        balance[b] += value
    assert balance == demand and all(abs(x-y) < q for x, y in zip(result, integer_flow))
    return result


def construct(q, h):
    r = h+1
    unit = rotation(q, r)
    left, left_of = matching(q, r, 0, unit)
    right, right_of = matching(q, r, 1, unit)
    n = (q-1)//r
    assert len(left) == len(right) == n
    outside = 2*n
    edges = [(outside if left_of[x] is None else left_of[x],
              outside if right_of[x] is None else n+right_of[x]) for x in range(q)]
    digits = []
    for j in range(1, h+1):
        if j == 1:
            residues = [x*pow(r,-1,q) % q for x in range(q)]
            demand = [0]*n + [1]*n + [-n]
        else:
            residues = [(pow(x,j,q)-x) % q for x in range(q)]
            demand = [0]*(2*n+1)
        flow = signed_tree_flow(edges, outside, demand)
        digit = round_modular_flow(q, edges, demand, flow, residues)
        least = min(digit)
        digits.append([v-least for v in digit])
    values = [0]*q
    for digit in reversed(digits):
        radix = h*max(digit)+1
        values = [old*radix+v for old, v in zip(values, digit)]
    least = min(values)
    values = [v-least for v in values]
    totals = [{sum(values[x] for x in e) for e in part} for part in [left,right]]
    assert len(totals[0]) == len(totals[1]) == 1
    low = min(totals[0])
    assert totals[1] == {low+1} and values[0] - values[1] == n
    sums = {sum(row) for row in combinations_with_replacement(values,h)}
    assert len(sums) == comb(q+h-1,h)
    proper = 0
    for x in range(2,q):
        if set(left[left_of[x]]).intersection(right[right_of[x]]) == {x}:
            proper += 1
    return {"q":q,"h":h,"span":max(values),"low":low,"high":low+1,
            "h_sums":len(sums),"matching_size":n,"proper_unit_witnesses":proper}, values, left, right


def replay():
    cases = {2:[7,13,19,31,43],3:[5,13,17,29,37,41,53,61,73,89,97],4:[11,31,41],5:[7,13,19]}
    receipts = [construct(q,h)[0] for h,primes in cases.items() for q in primes]
    return {"cases":len(receipts),"audited_sums":sum(row["h_sums"] for row in receipts),
            "rows":receipts}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
