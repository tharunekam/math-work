"""Exact finite checks for the dominant-source four-set extension."""
import hashlib
import itertools
import json
import math
import random
from fractions import Fraction as F
from pathlib import Path

from check_mixed_charging import add_optimal_fourth, check, defect, first_three


def T(s):
    r = s // 2
    return (2*r+1)*r*(r-1)//2 if s % 2 else r*(r-1)**2


def J(d):
    r = d // 2
    return d*T(r) if d % 2 else (r*(T(r)+T(r-1)) if r else 0)


def classification():
    roots = tag_cases = cases = zero_loss = 0
    root_pairs = list(itertools.combinations(range(4), 2))
    for root_bits in itertools.product((0, 1), repeat=6):
        E = {(a, b) if bit else (b, a) for (a, b), bit in zip(root_pairs, root_bits)}
        sources = [i for i in range(4) if all((i, j) in E for j in range(4) if j != i)]
        if not sources:
            continue
        assert len(sources) == 1
        source = sources[0]
        roots += 1
        neighbors = {i: [j for j in range(4) if (i, j) in E] for i in range(4)}
        indices = [(i, a, b) for i in range(4)
                   for a, b in itertools.combinations(neighbors[i], 2)]
        for tags in itertools.product((0, 1), repeat=len(indices)):
            tag_cases += 1
            local = {(i, a, b) if bit else (i, b, a) for (i, a, b), bit in zip(indices, tags)}
            edges = {(0, i) for i in range(4)} | {(1 << i, j) for i, j in E}
            for a, b in root_pairs:
                i, j = (a, b) if (a, b) in E else (b, a)
                s = (1 << a) | (1 << b)
                for k in range(4):
                    if k in (a, b):
                        continue
                    if k not in neighbors[i] or (i, j, k) in local:
                        edges.add((s, k))
            lower = [j for j in range(4) if j != source]
            local_cycle = all(sum((source, j, k) in local for k in lower if k != j) == 1
                              for j in lower)
            feasible = []
            for top in itertools.product((0, 1), repeat=4):
                cases += 1
                completed = edges | {(15 ^ (1 << i), i) for i in range(4) if top[i]}
                good = True
                for a, b in root_pairs:
                    s = (1 << a) | (1 << b)
                    i, j = [x for x in range(4) if x not in (a, b)]
                    x, y = (s, i) in completed, (s, j) in completed
                    p = x and (s | (1 << i), j) in completed
                    q = y and (s | (1 << j), i) in completed
                    if (x or y) and int(p)+int(q) != 1:
                        good = False
                        break
                if good:
                    feasible.append(top)
            expected_top = tuple(int(i != source) for i in range(4))
            assert feasible == ([expected_top] if local_cycle else [])
            zero_loss += len(feasible)
    return {"root_tournaments": roots, "tag_cases": tag_cases,
            "tag_top_configurations": cases, "zero_loss_configurations": zero_loss}


def charging():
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
                        assert w <= 1
                        for i, j in itertools.combinations(A-{a, b}, 2):
                            Dopen += w*defect(kept, s, i, j)
                    left = Dopen + math.comb(d-2, 2)*mixed["b0AA"] + (d-3)*mixed["b1AAA"]
                    assert left >= J(d)
                    records.append({"m": m, "d": d, "D2open": Dopen,
                                    "all_open_left": left, "J": J(d),
                                    "combined_left": left+mixed["left"],
                                    "combined_lower": J(d)+mixed["lower"]})
    return records


def arithmetic():
    for d in range(1001):
        assert 64*J(d) >= d**4-11*d**3
    grid = 0
    for denominator in range(1, 101):
        for numerator in range(denominator+1):
            q = F(numerator, denominator)
            x = q-F(2, 3)
            g = q**3*(4-3*q)/64
            rhs = F(59, 192)*(x+F(8, 177))**2+x*x*(1-3*x)*(3*x+5)/192
            assert g+x*x/3-F(55, 6372) == rhs >= 0
            assert q*q*(24-13*q) <= 11
            grid += 1
    return {"J_integer_checks": 1001, "rational_scalar_grid_checks": grid,
            "rate_cubed": str(F(8, 27)-F(55, 6372)/2),
            "finite_m_threshold": str(3+F(109, 288)/(F(2, 3)*F(55, 6372)))}


if __name__ == "__main__":
    result = {"formal_verification": False, "classification": classification(),
              "arithmetic": arithmetic(), "charging_checks": charging(),
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    Path(__file__).with_name("source-extension-checks.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({**{k: v for k, v in result.items() if k != "charging_checks"},
                      "charging_graphs_checked": len(result["charging_checks"])}, indent=2))
