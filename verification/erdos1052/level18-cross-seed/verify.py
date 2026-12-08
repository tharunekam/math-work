"""Verify the level-18 arithmetic certificates using only the Python standard library.

Run python verify.py next to certificates.json. Use --expect-rows to require an
exact count, --lean to bind the divisor list to a specific Lean source, and
--receipt to save the JSON result. This checks integers, not Lean elaboration.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re


BASE = 53
LEVEL = 18
PREVIOUS = [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def natural(x, minimum=0):
    require(type(x) is int and x >= minimum, f'invalid integer {x!r}')
    return x


def prime_verifier(lucas):
    checked = set()

    @cache
    def check(p):
        natural(p, 2)
        if p < 1000:
            require(all(p % i != 0 for i in range(2, isqrt(p) + 1)),
                    f'small composite {p}')
            return
        cert = lucas[str(p)]
        g = natural(cert['generator'], 2)
        factors = cert['factors']
        require(g < p and factors, f'invalid generator or empty factors for {p}')
        primes = set()
        product = 1
        for q, e in factors:
            natural(q, 2)
            natural(e, 1)
            require(q < p and q not in primes, f'invalid factor {q} for {p}')
            check(q)
            primes.add(q)
            product *= q**e
        require(product == p-1, f'incomplete factorization of {p}-1')
        require(pow(g,p-1,p) == 1, f'Fermat equality failed for {p}')
        for q in primes:
            require(gcd(pow(g,(p-1)//q,p)-1,p) == 1,
                    f'Lucas order check failed for {p}, factor {q}')
        checked.add(p)

    return check, checked


def divisors_are_irredundant(ds):
    return all(d % e for d in ds for e in ds if d != e)


@cache
def prime_powers(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def avoided_density(ds):
    """Exact CRT density of positive odd integers avoiding the given odd divisors."""
    minimal = []
    for d in sorted(set(ds)):
        if not any(d % e == 0 for e in minimal):
            minimal.append(d)
    return _avoided_density(tuple(minimal))


@cache
def _avoided_density(ds):
    if not ds:
        return Fraction(1)
    if ds[0] == 1:
        return Fraction(0)
    if len(ds) == 1:
        return 1 - Fraction(1, ds[0])

    # Divisors from coprime components impose independent conditions by CRT.
    groups = []
    for d in ds:
        joined = [d]
        for group in groups.copy():
            if any(gcd(d, e) > 1 for e in group):
                groups.remove(group)
                joined.extend(group)
        groups.append(joined)
    if len(groups) > 1:
        return prod(avoided_density(group) for group in groups)

    # Condition on the exponent of a shared prime. Beyond the highest exponent
    # tested, all valuations have the same effect and their weights sum to p^-maximum.
    counts = Counter(p for d in ds for p in prime_powers(d))
    p = max(counts, key=counts.get)
    valuations = [(d, prime_powers(d).get(p, 0)) for d in ds]
    maximum = max(v for _, v in valuations)
    density = Fraction(0)
    for k in range(maximum + 1):
        residual = [d // (p**v) for d, v in valuations if v <= k]
        weight = Fraction(1, p**k) if k == maximum else Fraction(p-1, p**(k+1))
        density += weight * avoided_density(residual)
    return density


def digest(bs):
    return hashlib.sha256(bs).hexdigest()


def verify(data_path, expected_rows=None, lean_path=None):
    raw = data_path.read_bytes()
    data = json.loads(raw)
    require(data['base'] == BASE and data['level'] == LEVEL, 'wrong base or level')
    require(data['previous'] == PREVIOUS, 'archived baseline differs')
    rows = data['rows']
    divisors = [natural(row['d'],3) for row in rows]
    require(divisors == sorted(set(divisors)) and divisors, 'empty or unordered divisor set')
    require(all(d % 2 for d in divisors), 'even odd-part divisor')
    require(all(d % b for d in divisors for b in PREVIOUS), 'covered by baseline')
    require(divisors_are_irredundant(divisors), 'redundant divisor')
    if expected_rows is not None:
        require(len(rows) == expected_rows, 'unexpected row count')
    check_prime, used = prime_verifier(data['lucas'])
    vertices = set()
    seed_powers = set()
    edges = set()
    kinds = Counter()
    for row in rows:
        d, paths, r = row['d'],row['paths'],row['r']
        check_prime(r)
        vertices.add(r)
        require(r not in (2,BASE), f'exceptional terminal for d={d}')
        require(type(paths) is list and len(paths) in (1,2), f'invalid paths for d={d}')
        for path in paths:
            require(type(path) is list and path, f'empty path for d={d}')
            for p in path:
                check_prime(p)
                require(p not in (2,BASE), f'exceptional vertex {p} for d={d}')
                vertices.add(p)
            q = path[0]
            require(pow(BASE,(1<<LEVEL)*d,q) == q-1, f'seed congruence for d={d}, q={q}')
            seed_powers.add((d,q))
            for p,q in zip(path,path[1:]):
                require((p+1) % q == 0, f'bad edge {p}→{q}')
                edges.add((p,q))
        if len(paths) == 1:
            require((paths[0][-1]+1) % (r*r) == 0, f'missing square for d={d}')
            kinds['square'] += 1
        else:
            a,b = (path[-1] for path in paths)
            require(a != b, f'same paying endpoint for d={d}')
            require((a+1) % r == 0 and (b+1) % r == 0, f'unpaid terminal for d={d}')
            name = 'same_seed_distinct_endpoints' if paths[0][0] == paths[1][0] else 'distinct_seeds'
            kinds[name] += 1
    require(set(data['lucas']) == {str(p) for p in used}, 'extra or missing Lucas certificates')
    before,after = 1-avoided_density(PREVIOUS),1-avoided_density(PREVIOUS+divisors)
    require(before == Fraction(95067602017,184060247137), 'baseline density mismatch')
    receipt = {
        'arithmetic_verdict':'passed','certificate_sha256':digest(raw),
        'level':LEVEL,'base':BASE,'rows':len(rows),'divisors':divisors,
        'ordinary_primes':len(vertices),'lucas_certificates':len(used),
        'seed_modular_powers':len(seed_powers),'distinct_successor_edges':len(edges),
        'rows_by_argument':dict(sorted(kinds.items())),
        'density_population':'positive odd cofactors t with v53(n) = 2^18 * t',
        'density_basis':'divisibility classes among odd integers, independent of existence of n',
        'excluded_by_previous':str(before),'excluded_by_combined':str(after),
        'additional_excluded':str(after-before),
        'share_of_previously_allowed_excluded':str((after-before)/(1-before)),
        'combined_percent':round(float(100*after),9),
        'additional_percentage_points':round(float(100*(after-before)),9)
    }
    if lean_path is not None:
        source = lean_path.read_bytes()
        decoded = source.decode('utf-8')
        table = re.search(r'def forbiddenDivisors\s*:\s*List ℕ\s*:=\s*\[([0-9,\s]+)\]', decoded)
        require(table, 'cannot find Lean forbiddenDivisors')
        listed = [int(x.strip()) for x in table.group(1).split(',')]
        require(listed == divisors, 'Lean and JSON divisor tables differ')
        receipt['lean_divisor_table_sha256_source'] = digest(source)
    return receipt


def main():
    default_data = Path(__file__).resolve().with_name('certificates.json')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('certificates',type=Path,nargs='?',default=default_data)
    parser.add_argument('--expect-rows',type=int)
    parser.add_argument('--lean',type=Path)
    parser.add_argument('--receipt',type=Path)
    args = parser.parse_args()
    receipt = verify(args.certificates,args.expect_rows,args.lean)
    output = json.dumps(receipt,indent=2,ensure_ascii=False)+'\n'
    if args.receipt:
        args.receipt.write_text(output,encoding='utf-8')
    print(output,end='')


if __name__ == '__main__':
    main()
