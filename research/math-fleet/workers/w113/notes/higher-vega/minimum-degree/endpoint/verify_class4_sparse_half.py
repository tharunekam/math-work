"""Exact sparse halves for the 11-type class-4 supports and the diagonal-free base."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm
from pathlib import Path
import hashlib
import json


BLOCK = {frozenset((30, 1696)), frozenset((172, 1554))}
TARGET = F(1, 54)


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**j * z * det([row[:j] + row[j+1:] for row in m[1:]])
               for j, z in enumerate(m[0]))


def affine_forms(types):
    m = [[F(c >> i & 1) for c in types] + [F(1)] for i in range(12)]
    piv = []
    for j in range(len(types)):
        k = len(piv)
        idx = next((i for i in range(k, len(m)) if m[i][j]), None)
        if idx is None:
            continue
        m[k], m[idx] = m[idx], m[k]
        s = m[k][j]
        m[k] = [t / s for t in m[k]]
        for i in range(len(m)):
            if i != k:
                v = m[i][j]
                m[i] = [a - v*b for a, b in zip(m[i], m[k])]
        piv.append(j)
    free = [j for j in range(len(types)) if j not in piv]
    assert all(not any(row) for row in m[len(piv):])
    return [(m[piv.index(j)][-1], *[-m[piv.index(j)][k] for k in free])
            if j in piv else (F(0), *(F(j == k) for k in free))
            for j in range(len(types))]


def evaluate(row, point):
    return row[0] + sum(a * b for a, b in zip(row[1:], point))


def vertices(inequalities):
    d = len(inequalities[0]) - 1
    out = set()
    for rows in combinations(sorted(set(inequalities)), d):
        mat = [list(row[1:]) for row in rows]
        den = det(mat)
        if not den:
            continue
        p = tuple(det([[(-rows[i][0] if j == k else mat[i][j])
                       for j in range(d)] for i in range(d)]) / den for k in range(d))
        if all(evaluate(row, p) >= 0 for row in inequalities):
            out.add(p)
    return sorted(out)


def automorphisms(rows):
    def extend(perm):
        i = len(perm)
        if i == 12:
            yield tuple(perm)
            return
        for j in range(12):
            if j not in perm and all((rows[i] >> k & 1) == (rows[j] >> v & 1)
                                     for k, v in enumerate(perm)):
                yield from extend(perm + [j])
    return list(extend([]))


def map_type(b, p):
    return sum(1 << p[i] for i in range(12) if b >> i & 1)


def verify_domain(types):
    # Each scaled type mass is three times its weight. Thus each landmark degree is one.
    n = len(types)
    forms = affine_forms(types)
    d = len(forms[0]) - 1
    graph = [[not (a & b) and frozenset((a, b)) not in BLOCK for b in types] for a in types]
    rows = forms[:]
    for nb in graph:
        rows.append(tuple(sum(f[k] for j, f in enumerate(forms) if nb[j])-int(k == 0)
                          for k in range(d + 1)))
    corners = vertices(rows)
    assert len(corners) >= d+1
    # Mass nonnegativity and the exact total 3 bound each free type coordinate.
    for k in range(d+1):
        assert sum(row[k] for row in forms) == (3 if k == 0 else 0)
    assert all(0 <= p[k] <= 3 for p in corners for k in range(d))
    edges = [(i, j) for i in range(n) for j in range(i) if graph[i][j]]
    neighbors = [sum(1 << j for j, yes in enumerate(row) if yes) for row in graph]
    @lru_cache(None)
    def masses(point):
        return tuple(evaluate(row, point) for row in forms)
    @lru_cache(None)
    def selected_order(w):
        den = lcm(2, *[v.denominator for v in w])
        cap = [int(v*den) for v in w]
        assert sum(cap) == 3*den
        total = [0]*(1<<n)
        energy = total[:]
        goal = 3*den//2
        for mask in range(1, 1<<n):
            bit = mask & -mask
            i = bit.bit_length()-1
            prev = mask ^ bit
            total[mask] = total[prev] + cap[i]
            energy[mask] = energy[prev] + cap[i]*total[neighbors[i] & prev]
        best = None
        for mask, m in enumerate(total):
            remaining = goal-m
            if remaining < 0 or best is not None and energy[mask] > best[0]:
                continue
            for i, v in enumerate(cap):
                if mask >> i & 1 or v < remaining:
                    continue
                candidate = (energy[mask] + remaining*total[mask & neighbors[i]], mask, i)
                if best is None or candidate < best:
                    best = candidate
        _, mask, i = best
        return [j for j in range(n) if mask>>j & 1] + [i] + [
            j for j in range(n) if not mask>>j & 1 and j != i]
    def witness(caps, order):
        remain = F(3,2)
        y = [F(0)]*n
        for i in order:
            y[i] = min(remain, caps[i])
            remain -= y[i]
        assert remain == 0 and all(0 <= v <= b for v,b in zip(y,caps))
        return y
    signature = hashlib.sha256()
    count, leaves, maxdepth, maxtop = 0, 0, 0, F(0)
    def visit(simplex, depth=0):
        nonlocal count, leaves, maxdepth, maxtop
        count += 1
        assert depth < 30
        maxdepth = max(depth, maxdepth)
        W = [masses(p) for p in simplex]
        center = tuple(sum(col)/len(simplex) for col in zip(*W))
        order = selected_order(center)
        y = [witness(w,order) for w in W]
        den = lcm(*[v.denominator for yy in y for v in yy])
        z = [[int(v*den) for v in yy] for yy in y]
        # Coefficients of invariant quadratic in simplex barycentric coordinates.
        top = max(sum(z[i][k]*z[j][l]+z[i][l]*z[j][k] for k,l in edges)
                  for i in range(len(z)) for j in range(i+1))
        actual = F(top, 18*den*den)
        if actual <= TARGET:
            leaves += 1
            maxtop = max(maxtop, actual)
            signature.update(bytes(order))
            return
        topdist, ii, jj = max((sum((x-y)**2 for x,y in zip(simplex[i],simplex[j])), -i, -j)
                              for i in range(len(simplex)) for j in range(i))
        assert topdist > 0
        i,j = -ii,-jj
        mid = tuple((a+b)/2 for a,b in zip(simplex[i],simplex[j]))
        signature.update(b'x')
        for k in (i,j):
            child = list(simplex)
            child[k] = mid
            visit(child,depth+1)
    full_simplices = 0
    for simplex in combinations(corners, d+1):
        mat = [[a-b for a,b in zip(p,simplex[0])] for p in simplex[1:]]
        if det(mat):
            full_simplices += 1
            visit(simplex)
    assert full_simplices
    return {"types":types,"parameter_dimension":d,"vertices":[list(map(str,p)) for p in corners],
            "root_simplices":full_simplices,"checked_tree_nodes":count,"terminal_simplices":leaves,
            "max_depth":maxdepth,"max_physical_coefficient":str(maxtop),
            "policy_trace_sha256":signature.hexdigest()}


def main():
    root = Path(__file__).resolve().parent
    four = json.loads((root/"class4-forced-six.json").read_text())
    original = json.loads((root/"critical-landmark-census.json").read_text())["4"]["classes"][4]
    required = set(four["required_types"])
    aut = automorphisms(original["rows"])
    pair = (1794,2076)
    maps = {}
    for p in aut:
        key = tuple(sorted(map_type(b,p) for b in pair))
        assert {map_type(b,p) for b in required} == required
        assert {frozenset(map_type(b,p) for b in uv) for uv in BLOCK} == BLOCK
        maps.setdefault(key,p)
    assert set(maps) == {tuple(sorted(r["optional_edge_types"])) for r in four["optional_edge_profiles"]}
    proof = {"target":str(TARGET),"slot_automorphisms":len(aut),
             "optional_pair_maps":{str(k):v for k,v in sorted(maps.items())},
             "nine_type_both_pairs_absent":verify_domain(sorted(required)),
             "eleven_type_representative":verify_domain(sorted(required | set(pair)))}
    print(json.dumps(proof,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
