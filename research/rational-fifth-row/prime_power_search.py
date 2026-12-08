"""Find new fifth rows in the 71 Urpala–Egense tables, by two square differences."""
import argparse
import hashlib
import itertools
import json
import math
import subprocess
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path


@cache
def factor(n):
    assert n >= 1
    result = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] += 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] += 1
    return result


def divisors(factors):
    values = [1]
    for p, exponent in factors.items():
        values = [x * p**j for x in values for j in range(exponent + 1)]
    return sorted(values)


def square(n):
    return n >= 0 and math.isqrt(n)**2 == n


def covered(q, multiplier):
    reduced = q // 2 if q % 2 == 0 else q
    return reduced % multiplier == 0 and len(factor(reduced//multiplier)) <= 1


def make_tasks(rows, multiplier):
    tasks = []
    for table_id, (row_roots, b, _) in enumerate(rows, 1):
        assert len(row_roots) == 4 and len(b) == 6 and row_roots[0] == b[0]
        assert row_roots == sorted(set(row_roots)) and b == sorted(set(b))
        assert all(square(a*a + z*z - b[0]**2) for a in row_roots for z in b)
        factors = {(i, j): factor(b[j]-b[i]) + factor(b[j]+b[i])
                   for i, j in itertools.combinations(range(6), 2)}
        extra = factor(multiplier) + factor(multiplier)
        ds = {pair: divisors(f + extra) for pair, f in factors.items()}
        def cost(triple):
            i, j, k = triple
            return len(ds[i, j]) * len(ds[i, k])
        partitions = [(t, tuple(i for i in range(6) if i not in t))
                      for t in itertools.combinations(range(6), 3) if t[0] == 0]
        chosen = min(partitions, key=lambda p: (cost(p[0])+cost(p[1]), p))
        for i, j, k in chosen:
            pairs = [((b[s]**2 - b[i]**2)*multiplier**2, ds[i, s]) for s in (j, k)]
            # All unsigned native operations on differences or divisor sums fit 128 bits.
            assert pairs[0][0] + pairs[1][0] < 2**126
            tasks.append((multiplier, table_id, (i, j, k), pairs, factors[i, j]))
    return tasks


def direct_control(b, triple, difference_factors, limit, multiplier):
    """Independent fixed-q enumeration with the full factors of D*q² and ordered roots."""
    i, j, k = triple
    difference = b[j]**2 - b[i]**2
    found = set()
    for q in range(1, limit+1):
        if not covered(q, multiplier):
            continue
        product = difference*q*q
        for e in divisors(difference_factors + factor(q) + factor(q)):
            if e*e > product:
                break
            f = product // e
            if (f-e) % 2:
                continue
            u = (f-e)//2
            if math.gcd(u, q) == 1 and square(u*u+(b[k]**2-b[i]**2)*q*q):
                found.add((u, q))
    return found


def execute(rows, tasks, engine, control):
    input_lines = [str(len(tasks))]
    total_pairs = 0
    pairs_per_multiplier = Counter()
    for multiplier, _, _, pairs, _ in tasks:
        pair_count = len(pairs[0][1])*len(pairs[1][1])
        total_pairs += pair_count
        pairs_per_multiplier[multiplier] += pair_count
        for difference, ds in pairs:
            input_lines.append(' '.join(map(str, [difference, len(ds), *ds])))
    run = subprocess.run([engine], input='\n'.join(input_lines)+'\n',
                         capture_output=True, text=True, check=True)
    assert not run.stderr
    output = iter(run.stdout.splitlines())
    records = [set() for _ in tasks]
    current = -1
    for line in output:
        if line.startswith('task '):
            current += 1
            assert line == f'task {current}'
            continue
        h_index, root = map(int, line.split())
        assert current >= 0 and root > 0
        multiplier, table_id, (i, j, k), pairs, _ = tasks[current]
        d, ds = pairs[0]
        h = ds[h_index]
        gap = abs(root*root*(d//h)-h)
        b = rows[table_id-1][1]
        # Odd q gives 2u=gap. Even q=2*root gives u=gap after halving both factors.
        candidates = []
        if multiplier*root % 2 and gap % 2 == 0:
            candidates.append((gap//2, multiplier*root))
        candidates.append((gap, 2*multiplier*root))
        for u, q in candidates:
            if math.gcd(u, q) != 1:
                continue
            if all(square(u*u+(b[s]**2-b[i]**2)*q*q) for s in (j, k)):
                records[current].add((u, q))
    assert current == len(tasks)-1
    table_rows = [set() for _ in rows]
    control_count = 0
    control_per_multiplier = Counter()
    for (multiplier, table_id, triple, _, base_factors), coords in zip(tasks, records, strict=True):
        a, b, _ = rows[table_id-1]
        small = {(u, q) for u, q in coords if q <= control and covered(q, multiplier)}
        assert small == direct_control(b, triple, base_factors, control, multiplier)
        control_count += len(small)
        control_per_multiplier[multiplier] += len(small)
        for u, q in coords:
            x = Fraction(u*u, q*q) - b[triple[0]]**2
            assert math.isqrt(x.denominator) == q
            table_rows[table_id-1].add(x)
        if multiplier == 1:
            assert {i*i - b[0]**2 for i in a} <= table_rows[table_id-1]
    counts = Counter()
    denom_by_hits = Counter()
    strong = []
    witnesses = []
    caps = []
    for table_id, ((a, b, _), xs) in enumerate(zip(rows, table_rows, strict=True), 1):
        old = {r*r-b[0]**2 for r in a}
        limits = []
        for j in range(6):
            v = [r*r for n, r in enumerate(b) if n != j]
            span = min(v[s+2]-v[s] for s in range(3))
            limits.append(math.isqrt(span))
        caps.append(limits)
        for x in sorted(xs):
            q = math.isqrt(x.denominator)
            hits = [j for j, r in enumerate(b) if square(x.numerator+x.denominator*r*r)]
            assert len(hits) >= 3
            counts['known' if x in old else 'extra_'+str(len(hits))] += 1
            if x in old:
                assert len(hits) == 6
                continue
            if len(hits) >= 4:
                denom_by_hits[(len(hits), 'integer' if q==1 else
                               'covered_fraction' if any(covered(q,m) for m in pairs_per_multiplier) else 'other_fraction')] += 1
                strong.append([table_id,x.numerator,x.denominator,hits])
            if len(hits) >= 5:
                rr = sorted([int(z*q*q) for z in old] + [x.numerator])
                cc = sorted([b[j]**2*q*q for j in hits[:5]])
                t = rr[0]
                rr, cc = [s-t for s in rr], [v+t for v in cc]
                assert len(set(rr))==len(set(cc))==5 and min(rr+cc)>=0
                sq = [[math.isqrt(s+v) for v in cc] for s in rr]
                assert all(sq[i][j]**2 == rr[i]+cc[j] for i in range(5) for j in range(5))
                witnesses.append(dict(table=table_id,rows=rr,columns=cc,roots=sq))
    return dict(tables=len(rows), anchor_triples=len(tasks), divisor_pairs=total_pairs,
                divisors_by_multiplier=dict(pairs_per_multiplier),
                control_points_by_multiplier=dict(control_per_multiplier),
                engine_output_sha256=hashlib.sha256(run.stdout.encode()).hexdigest(),
                direct_control_max_denominator=control, direct_control_triple_points=control_count,
                coverage_counts=dict(sorted(counts.items())),
                four_or_more_by_denominator={'/'.join(map(str,k)):v for k,v in sorted(denom_by_hits.items())},
                odd_prime_power_caps_by_omitted_column=caps,
                additional_four_or_more=strong, witnesses=witnesses)


def main():
    cl = argparse.ArgumentParser(description=__doc__)
    cl.add_argument('--engine', type=Path, required=True)
    cl.add_argument('--seeds', type=Path, default=Path(__file__).with_name('seeds.json'))
    cl.add_argument('--output', type=Path, required=True)
    cl.add_argument('--control', type=int, default=100)
    cl.add_argument('--multipliers', type=int, nargs='+', default=[1,2,3,5])
    opts = cl.parse_args()
    assert opts.control >= 1 and all(m >= 1 for m in opts.multipliers)
    assert len(set(opts.multipliers)) == len(opts.multipliers)
    rows = json.loads(opts.seeds.read_text())
    tasks = [task for m in opts.multipliers for task in make_tasks(rows,m)]
    result = execute(rows, tasks, opts.engine.resolve(), opts.control)
    result['seeds_sha256'] = hashlib.sha256(opts.seeds.read_bytes()).hexdigest()
    opts.output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in
          {'odd_prime_power_caps_by_omitted_column','additional_four_or_more'}},indent=2))


if __name__ == '__main__':
    main()
