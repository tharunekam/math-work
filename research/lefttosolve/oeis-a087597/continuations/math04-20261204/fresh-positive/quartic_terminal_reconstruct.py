"""Exact quartic coefficient reconstruction from a finite terminal list and s3 interval."""
import argparse
import hashlib
import json
import sys
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
PELL = HERE.parent / 'pell'
sys.path.insert(0, str(PELL))
from inverse_cubic import high_rows, read_signed
from inverse_output import jumps

TERMINALS = HERE / 'cubic-terminal-100m.json'
RAW = {2: 4, 5: 2, 8: 8}
MOD = 1000


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tables():
    known = [[read_signed(e, digit)[0] % MOD for digit in range(10)]
             for e in range(MOD)]
    possible = [set(row) for row in known]
    return known, possible


def walk(s3, terminals, known, possible, counts):
    modulus = 2 * s3
    square_roots = {}
    for residue in range(modulus):
        square_roots.setdefault(residue * residue % modulus, []).append(residue)
    tops = [row for row in high_rows(s3)
            if abs(row[0]) in {RAW[row[3]] * 10**j for j in range(4)} and row[1] % 20 == 0]
    counts['primitive_top_rows'] += len(tops)
    hits = []
    for s0, r0, d0, a0 in terminals:
        y0 = 2 * s0 + 1
        first_residues = {}
        for c in range(0, MOD, 5):
            key = (known[-r0 * c % MOD][d0], c % 2)
            first_residues.setdefault(key, []).append(c)
        for r4, r2, d5, top in tops:
            if r0 * r4 % 5:
                continue
            e4 = -(r2 * r2 + 2 * r0 * r4) // 8
            for d3 in range(10):
                B4, d4 = read_signed(e4, d3)
                M, rem = divmod(B4, 5)
                if rem or M <= modulus:
                    continue
                bound = isqrt(M - modulus)
                for u in square_roots.get(M % modulus, ()):
                    if u % 2 != r4 // 4 % 2:
                        continue
                    for s2 in range(u or modulus, bound + 1, modulus):
                        s1 = (M - s2 * s2) // modulus
                        if (s1 + s2 - r2 // 4) % 2:
                            continue
                        counts['middle_square_choices'] += 1
                        B1 = 5 * y0 * s1
                        B5 = 10 * s2 * s3
                        B2 = 5 * (s1 * s1 + y0 * s2)
                        B3 = 5 * (y0 * s3 + 2 * s1 * s2)
                        for c in first_residues.get((B1 % MOD, s1 % 2), ()):
                            if known[-r4 * c % MOD][d4] != B5 % MOD:
                                continue
                            if B2 % MOD not in possible[(-2*c*c - r0*(r2//4)) % MOD]:
                                continue
                            if B3 % MOD not in possible[-c*r2 % MOD]:
                                continue
                            break
                        else:
                            continue
                        counts['low_three_digit_choices'] += 1
                        for upper, e5 in bounded_jumps(B5, d4):
                            if upper != d5:
                                continue
                            c, rem = divmod(-e5, r4)
                            if rem or c % 5 or (c - s1) % 2:
                                continue
                            counts['group_5_signed_choices'] += 1
                            first, d1 = read_signed(-r0*c, d0)
                            if first != B1:
                                continue
                            counts['group_1_equalities'] += 1
                            second, d2 = read_signed(-2*c*c - r0*(r2//4), d1)
                            if second != B2:
                                continue
                            counts['group_2_equalities'] += 1
                            if read_signed(-c*r2, d2) != (B3, d3):
                                continue
                            counts['group_3_equalities'] += 1
                            r1 = 4*c
                            if (r0 + r1 + r2 + r4) % 3:
                                continue
                            sign = 1 if r4 > 0 else -1
                            P = [(sign*r0-3)//2, sign*r1//2, sign*r2//2, 0, sign*r4//2]
                            hits.append(dict(P=P, S=[s0,s1,s2,s3], units=a0, high=top))
    return hits


# inverse_output.jumps has unbounded memoization for its short search.  The
# algorithm is unchanged here; cap the cache of full B5 words across terminals.
bounded_jumps = lru_cache(16384)(jumps.__wrapped__)


def run(first, last):
    assert 1 <= first <= last
    terminals = json.loads(TERMINALS.read_text())['terminal_rows']
    for s0, r0, d0, a0 in terminals:
        assert read_signed((9-r0*r0)//8-a0, a0) == (5*s0*(s0+1), d0)
    known, possible = tables()
    counts = Counter()
    hits = []
    for s3 in range(first+(first%2), last+1, 2):
        hits += walk(s3, terminals, known, possible, counts)
    paths = [Path(__file__), HERE/'quartic-terminal-construction.md', TERMINALS,
             PELL/'inverse_cubic.py', PELL/'inverse_output.py']
    return dict(shape='genuine strict P/3 plateau quartic input, cubic output',
                s3_inclusive=[first,last],normalized_decimal_shifts_inclusive=[0,3],
                terminal_rows=len(terminals),all_positive_odd_r0_through=10**8,
                all_s0_through=15811387,other_coefficients_unrestricted=True,
                counts=dict(counts),hits=hits,full_target_checked=False,
                source_sha256={p.name:digest(p) for p in paths})


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('first',type=int)
    p.add_argument('last',type=int)
    a = p.parse_args()
    print(json.dumps(run(a.first,a.last),indent=2))
