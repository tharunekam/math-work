"""Exact rational and finite graph checks of the joint cycle/cut bound."""
import hashlib
import itertools
import json
import math
import random
from fractions import Fraction as F
from pathlib import Path

from check_mixed_charging import add_optimal_fourth, check, defect, first_three


def h(u, c):
    u, c = F(u), F(c)
    return 5*u**3/32+c*u*u/4 if u <= 2*c else u**3/8+3*c*u*u/8-c*c*u/8


def L(u, c):
    u, c = F(u), F(c)
    return h(u, c)-u*u/2-c*u/2+3*u/8


def G(q):
    return q**3*(16-11*q)/256 if q <= F(4, 5) else (-9*q**4+14*q**3-4*q*q)/64


def cycles(vertices, arcs):
    return sum(all(sum((i, j) in arcs for j in tr if j != i) == 1 for i in tr)
               for tr in itertools.combinations(vertices, 3))


def tournament_checks():
    counts = 0
    jensen_counts = 0
    for u in range(6):
        pairs = list(itertools.combinations(range(u), 2))
        for bits in range(1 << len(pairs)):
            E = {(a, b) if bits & (1 << k) else (b, a) for k, (a, b) in enumerate(pairs)}
            degrees = [sum((i, j) in E for j in range(u)) for i in range(u)]
            cyc = cycles(range(u), E)
            maximum_cut = max((sum((i, j) in E for i in range(u) for j in range(u)
                                   if cut & (1 << i) and not cut & (1 << j))
                               for cut in range(1 << u)), default=0)
            for c in range(9):
                bad = math.comb(u, 3)+c*math.comb(u, 2)-cyc-c*maximum_cut
                assert bad >= L(u, c), (u, c, bad, L(u, c))
                counts += 1
                if u and (c or u >= 4):
                    assert sum(max(0, L(r, c)) for r in degrees) >= u*L(F(u-1, 2), c)
                    jensen_counts += 1
    return {"tournament_c_parameters_checked": counts,
            "root_degree_jensen_checks": jensen_counts}


def actual_joint_score(m, edges):
    A = {i for i in range(m) if (0, i) in edges}
    C = set(range(m))-A
    T = set()
    for a, b in itertools.combinations(sorted(A), 2):
        T.add((b, a) if (1 << b, a) in edges else (a, b))
    score = 0
    for i in A:
        U = {j for j in A if (i, j) in T}
        neighbors = U | C
        R = set()
        for j, k in itertools.combinations(sorted(neighbors), 2):
            first_j, first_k = (1 << i, j) in edges, (1 << i, k) in edges
            route_j = first_j and (((1 << i) | (1 << j)), k) in edges
            route_k = first_k and (((1 << i) | (1 << k)), j) in edges
            assert not (route_j and route_k)
            R.add((k, j) if first_j and first_k and route_k else (j, k))
        good_mixed = sum((j, k) in R and (k, z) in R and (z, j) in R
                         for z in C for j in U for k in U if j != k)
        score += math.comb(len(U), 3)+len(C)*math.comb(len(U), 2)-cycles(U, R)-good_mixed
    return score


def charging_checks():
    rng = random.Random(860033)
    records = []
    for m in range(6, 10):
        for initial_d in range(3, m):
            for trial in range(3):
                edges = add_optimal_fourth(m, first_three(m, initial_d, rng), rng)
                for delete_rate in (0, 0.03, 0.15, 0.35):
                    kept = edges if not delete_rate else {e for e in sorted(edges)
                                                          if rng.random() >= delete_rate}
                    mixed = check(m, kept)
                    A = {i for i in range(m) if (0, i) in kept}
                    d = len(A)
                    if d < 3:
                        continue
                    Dopen = 0
                    for a, b in itertools.combinations(A, 2):
                        s = (1 << a) | (1 << b)
                        w = int((1 << a, b) in kept)+int((1 << b, a) in kept)
                        for i, j in itertools.combinations(A-{a, b}, 2):
                            Dopen += w*defect(kept, s, i, j)
                    left = mixed["left"]+Dopen+math.comb(d-2, 2)*mixed["b0AA"]+(d-3)*mixed["b1AAA"]
                    score = actual_joint_score(m, kept)
                    lower = d*L(F(d-1, 2), m-d)
                    assert left >= score >= lower, (m, d, left, score, lower)
                    records.append({"m": m, "d": d, "charged_left": left,
                                    "actual_joint_score": score, "finite_lower": str(lower)})
    return records


def arithmetic_checks():
    lam = F(8849, 960336)
    finite = scalar = 0
    for m in range(4, 121):
        for d in range(m+1):
            q = F(d, m)
            bound = d*L(F(d-1, 2), m-d) if d else F(0)
            assert bound / m**4 >= G(q)-F(11, 64*m), (m, d)
            finite += 1
    for den in range(1, 101):
        for num in range(den+1):
            q = F(num, den)
            x = q-F(2, 3)
            g1 = q**3*(16-11*q)/256
            rhs = F(247, 768)*(x+F(112, 2223))**2+x*x*(1-3*x)*(11*x+17)/768
            assert g1+x*x/3-lam == rhs >= 0
            if q >= F(4, 5):
                factor = (5*q-4)*(49+(1-q)*(1125*q*q+275*q+95))/40000
                assert G(q)-F(9, 625) == factor >= 0
            assert G(q)+x*x/3 >= lam
            scalar += 1
    return {"finite_m_d_checks": finite, "scalar_grid_checks": scalar,
            "lambda": str(lam), "rate_cubed": str(F(8, 27)-lam/2),
            "finite_m_threshold": str(3+F(109, 192)/lam)}


if __name__ == "__main__":
    result = {"formal_verification": False, "tournaments": tournament_checks(),
              "arithmetic": arithmetic_checks(), "charging_checks": charging_checks(),
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    Path(__file__).with_name("joint-tradeoff-checks.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({**{k: v for k, v in result.items() if k != "charging_checks"},
                      "charging_graphs_checked": len(result["charging_checks"])}, indent=2))
