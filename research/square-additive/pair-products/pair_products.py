"""Enumerate rational square rows with a half-integral paired product."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
import hashlib
import json
from math import isqrt, prod
from pathlib import Path


@cache
def factor_positive(n):
    if n < 1:
        raise ValueError("expected a positive difference factor")
    factors = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] += 1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        factors[n] += 1
    return factors


def divisors(factors):
    # Balance the two divisor lists by size. Some catalogue products have
    # tens of millions of divisors but their two halves fit in memory.
    groups = [[], []]
    sizes = [1, 1]
    for p, e in sorted(factors.items(), key=lambda item: -item[1]):
        side = 0 if sizes[0] <= sizes[1] else 1
        groups[side].append((p, e))
        sizes[side] *= e+1

    def partial(group):
        values = [1]
        for p, e in group:
            base = values[:]
            power = 1
            for _ in range(e):
                power *= p
                values.extend(power*x for x in base)
        return values

    left, right = map(partial, groups)
    for x in left:
        for y in right:
            yield x*y


def square_integer(n):
    return n >= 0 and isqrt(n)**2 == n


def square_rational(x):
    return square_integer(x.numerator) and square_integer(x.denominator)


def possible_offsets(a, b, c, d, N):
    """Solve the exact polynomial for |2(sqrt(F) ± sqrt(G))| = N."""
    L = a+b-c-d
    K = a*b-c*d
    if N == 0:
        if L == 0:
            assert K != 0
            return set()
        return {Fraction(-K, L)}
    U = N*N + 4*K
    A = 16*(L*L-N*N)
    B = 8*L*U - 16*N*N*(a+b)
    C = U*U - 16*N*N*a*b
    if A == 0:
        if B == 0:
            assert C != 0
            return set()
        return {Fraction(-C, B)}
    disc = B*B-4*A*C
    if not square_integer(disc):
        return set()
    s = isqrt(disc)
    return {Fraction(-B+s, 2*A), Fraction(-B-s, 2*A)}


def signed_products_match(t, columns):
    roots = []
    for column in columns:
        val = t+column
        if not square_rational(val):
            return False
        roots.append(Fraction(isqrt(val.numerator), isqrt(val.denominator)))
    a,b,c,d = roots
    return any((2*(a*b+s*c*d)).denominator == 1 for s in (-1,1))


def quartet_offsets(columns, quartet, factor_gap):
    """Return all rows for this quartet and the number of enumerated divisors.

    factor_gap(i,j) supplies the complete positive factorization of the
    nonzero |columns[i]-columns[j]|. The callback may exploit a known square
    representation. All remaining arithmetic uses unlimited-size integers.
    """
    plans = []
    for i,j,k,l in permutations(quartet):
        k1 = (columns[i]-columns[k])*(columns[j]-columns[l])
        k2 = (columns[i]-columns[l])*(columns[j]-columns[k])
        factors = Counter({2:2}) + factor_gap(i,k) + factor_gap(j,l)
        cost = prod(e+1 for e in factors.values())
        plans.append((cost,(i,j,k,l),k1,k2,factors))
    cost, inds, k1, k2, factors = min(plans, key=lambda p: (p[0],p[1]))
    ordered = [columns[i] for i in inds]
    product = 4*abs(k1)
    assert prod(p**e for p,e in factors.items()) == product
    roots = set()
    candidates = 0
    tested = 0
    for r in divisors(factors):
        s = product//r
        if r>s or r%2 != s%2:
            continue
        tested += 1
        N = (s+r)//2 if k1>0 else (s-r)//2
        if not square_integer(N*N-4*k2):
            continue
        candidates += 1
        for t in possible_offsets(*ordered,N):
            if signed_products_match(t, ordered):
                roots.add(t)
    return roots, {"divisors":cost, "factor_pairs":tested, "two_square_tests_passed":candidates}


def scan_table(columns, factor_gap):
    found = {}
    counts = Counter()
    for group in combinations(range(len(columns)),4):
        offsets, stats = quartet_offsets(columns,group,factor_gap)
        counts.update(stats)
        counts["quartets"] += 1
        for t in offsets:
            hits = tuple(j for j,c in enumerate(columns) if square_rational(t+c))
            assert set(group).issubset(hits)
            found[t] = hits
    return found, counts


def controls():
    # Constant, linear, repeated-root and zero-cell handling are checked
    # separately from the full catalogue enumeration.
    assert Fraction(0) in possible_offsets(1,4,9,16,20)
    assert Fraction(0) in possible_offsets(1,36,4,9,0)
    assert not possible_offsets(1,4,2,3,0)
    assert Fraction(0) in possible_offsets(0,1,4,9,12)
    for base in (0,-7,13):
        roots = [1,2,3,4,6]
        cols = [v*v-base for v in roots]
        fs = lambda i,j: factor_positive(abs(cols[i]-cols[j]))
        found, _ = scan_table(cols, fs)
        assert found[Fraction(base)] == tuple(range(5))
    # All five projective sign classes in these fixtures are distinct. For
    # four blocks the second-level collision must be genuinely disjoint.
    for q, blocks, masks, expect in [
        (1155, 4, [0,1,2,4,7], True),
        (2310, 4, [0,1,2,4,7], True),
        (420, 4, [0,1,2,4,7], True),
        (15015, 5, [0,1,2,4,8], False),
    ]:
        pp = sorted(factor_positive(q).items())
        active = [(p,e) for p,e in pp if p!=2 or e>1]
        assert len(active)==blocks
        M = q*q
        roots = []
        for k,mask in enumerate(masks):
            signs = [1] + [(-1 if mask & (1<<j) else 1) for j in range(blocks-1)]
            chosen = dict(zip(active,signs))
            u = 0
            for p,e in pp:
                t = p**(2*e)
                sign = chosen.get((p,e),1)
                if p==2 and e>1 and k%2==0:
                    sign += t//2
                u += sign * (M//t) * pow(M//t, -1, t)
            roots.append((u % M) + M*(k+1))
        effective = M if q%2 else M//2
        assert all((u*u-1)%M==0 for u in roots)
        assert all((u-v)%effective and (u+v)%effective for u,v in combinations(roots,2))
        columns = [(u*u-1)//M + 7 for u in roots]
        known = Fraction(1,M)-7
        assert all(square_rational(known+b) for b in columns)
        found,_ = scan_table(columns, lambda i,j: factor_positive(abs(columns[i]-columns[j])))
        assert (known in found) == expect
        if expect:
            assert found[known] == tuple(range(5))


def run(seeds_path):
    rows = json.loads(seeds_path.read_text())
    counts = Counter()
    four = []
    witnesses = []
    for number, (known_roots, roots, _) in enumerate(rows,1):
        columns = [x*x for x in roots]
        def factor_gap(i,j):
            return factor_positive(abs(roots[i]-roots[j])) + factor_positive(roots[i]+roots[j])
        found, stats = scan_table(columns, factor_gap)
        counts.update(stats)
        old = {Fraction(x*x-columns[0]) for x in known_roots}
        assert all(found[t] == tuple(range(len(columns))) for t in old)
        counts["recovered_published_rows"] += len(old)
        for t, hits in sorted(found.items()):
            if t in old:
                continue
            record = [number,t.numerator,t.denominator,list(hits)]
            if len(hits)>=5:
                witnesses.append(record)
            else:
                four.append(record)
    return {"tables":len(rows), "counts":dict(sorted(counts.items())),
            "seeds_sha256":hashlib.sha256(seeds_path.read_bytes()).hexdigest(),
            "four_column_rows":four, "new_five_column_rows":witnesses}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    controls()
    report = run(args.seeds)
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"tables":report["tables"], "counts":report["counts"],
                      "additional_four":len(report["four_column_rows"]),
                      "new_five":report["new_five_column_rows"]}))
