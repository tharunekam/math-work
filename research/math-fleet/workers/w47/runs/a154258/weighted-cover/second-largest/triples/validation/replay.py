"""Audit stride arithmetic, every lift fraction, and finite triple-cover obstructions."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path


def primes(bound):
    return [p for p in range(2,bound+1) if all(p % d for d in range(2,isqrt(p)+1))]


@cache
def sequence(p):
    values = [0, 1]
    while len(values) < 4 or values[-2:] != [0, 1]:
        values.append((values[-1]+values[-2]) % p)
    return tuple(values[:-2])


@cache
def samples(parity, n, seed, span):
    mask = (1 << 64)-1
    state = seed

    def next_word():
        nonlocal state
        state = (state+0x9e3779b97f4a7c15) & mask
        word = (state ^ (state >> 30))*0xbf58476d1ce4e5b9 & mask
        word = (word ^ (word >> 27))*0x94d049bb133111eb & mask
        return word ^ (word >> 31)

    rows = []
    while len(rows) < n:
        s, t = 2+next_word()%span, 2+next_word()%span
        odd_terms = int(s%3 != 0)+int(t%3 != 0)
        if odd_terms == 0 or odd_terms%2 == parity:
            continue
        if parity == 0 and s%6 in (2,4) and t%6 == 0:
            continue
        rows.append((s,t))
    return tuple(rows)


@cache
def lift_cost(p, coset_modulus, shift):
    # Collapse the two orbits to their marginal multisets first. Each linear
    # index contributes once to each distinct value in its triple. Then the
    # modular convolution with the square histogram counts failed pairs.
    f = sequence(p)
    period = len(f)
    g = coset_modulus
    small = period//g
    aa = []
    bb = []
    for j in range(g):
        a, b = Counter(), Counter()
        for s in range(j,period,g):
            a.update({f[(s+i*shift)%period] for i in range(3)})
            b[f[s]**2 % p] += 1
        aa.append(tuple(a.items()))
        bb.append(tuple(b.items()))
    maximum = 0
    for a in set(aa):
        for b in set(bb):
            c = [0]*p
            for x, multiplicity in a:
                for y, count in b:
                    c[(x+y)%p] += multiplicity*count
            maximum = max(maximum,max(c))
    assert 0 < maximum <= small**2
    return Fraction(maximum,small**2)


@cache
def column(p, step, parity, n, seed, span):
    f = sequence(p)
    period = len(f)
    data = [bytearray((n+7)//8) for _ in range(p)]
    for i,(s,t) in enumerate(samples(parity,n,seed,span)):
        square = f[t%period]**2
        for k in range(3):
            residue = (f[(s+k*step)%period]+square)%p
            data[residue][i>>3] |= 1 << (i&7)
    return tuple(int.from_bytes(v,'little') for v in data)


def explore(columns, whole):
    visited, branched, insufficient, nonempty_leaves = Counter(), Counter(), Counter(), Counter()
    weighted_cuts = Counter()

    def visit(depth, alive):
        visited[depth] += 1
        if not alive:
            return True
        if depth == len(columns):
            nonempty_leaves[depth] += 1
            return False
        # Fixed column order and exhaustive branching. At a leaf the only
        # certificate is an integer sum of separate column maxima. Three
        # bit planes encode row weights between zero and seven.
        planes = [alive,0,0]
        for iteration in range(7):
            active_planes = [(i,m) for i,m in enumerate(planes) if m]
            total = sum(m.bit_count()<<i for i,m in active_planes)
            largest = 0
            touched, multiply = 0,0
            for options in columns[depth:]:
                if iteration:
                    value,mask = max((sum((m&r).bit_count()<<i for i,m in active_planes),r) for r in options)
                else:
                    value,mask = max(((alive&r).bit_count(),r) for r in options)
                largest += value
                multiply |= touched&mask
                touched |= mask
            if largest < total:
                insufficient[depth] += 1
                weighted_cuts[iteration] += 1
                return False
            # Add one to untouched rows and subtract one from multiply hit
            # rows, clipping into [0,7]. Future pruning rechecks every weight.
            if depth == 0 or largest > total*2:
                break
            plus = alive&~touched&~(planes[0]&planes[1]&planes[2])
            minus = alive&multiply&(planes[0]|planes[1]|planes[2])
            for i,bits in enumerate(planes):
                planes[i] = bits^plus^minus
                plus,minus = plus&bits,minus&~bits
        branched[depth] += 1
        return any(visit(depth+1,alive&~mask) for mask in columns[depth])

    exists = visit(0,whole)
    return {'cover': exists,'nodes':sum(visited.values()),'max_depth':max(visited),
            'visited_by_depth':dict(sorted(visited.items())),'capacity_cuts_by_depth':dict(sorted(insufficient.items())),
            'cuts_by_weight_iteration':dict(sorted(weighted_cuts.items())), 'exhausted_with_survivor':sum(nonempty_leaves.values()),'branch_nodes':sum(branched.values())}


def small_test():
    from itertools import product
    # Two ternary columns on four rows. Each column can offer overlapping
    # masks just as the triple rows can have multiple residues in a column.
    pool = [(0,0,0), (0,1,2), (3,5,9), (3,6,12), (0,7,15), (8,6,1), (10,9,5)]
    checks = positive = exact_boundary = 0
    for c1,c2 in product(pool,repeat=2):
        for live in range(1,16):
            expected = any((live&~(a|b)) == 0 for a,b in product(c1,c2))
            assert explore((c1,c2),live)['cover'] == expected
            checks += 1
            positive += expected
            exact_boundary += expected and sum(max((live&m).bit_count() for m in col) for col in (c1,c2)) == live.bit_count()
    assert 0 < positive < checks and exact_boundary
    return {'tests':checks,'coverable':positive,'coverable_at_exact_capacity':exact_boundary}


def default_receipt():
    return Path(__file__).resolve().parents[1]/'b151.json'


def audit(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    bound = data['bound']
    small = primes(bound)[1:]
    periods = {p:len(sequence(p)) for p in small}
    period_lcm = lcm(6,*periods.values())
    assert period_lcm == data['period_lcm']
    by_factor = {int(p):d for p,d in data['steps'].items()}
    for ell,d in by_factor.items():
        assert ell in primes(ell) and d%6 == 0 and period_lcm%d == 0
        quotient = period_lcm//d
        assert quotient > 1
        while quotient % ell == 0:
            quotient //= ell
        assert quotient == 1
    g = gcd(*by_factor.values())
    assert g == data['step_gcd'] == gcd(period_lcm,48)
    blocks = data['blocks']
    assert sorted(b['ell'] for b in blocks) == sorted(by_factor)
    finite = {}
    by_stride = {}
    lift_fractions = 0
    group_steps = 0
    min_slack = Fraction(1)
    for block in blocks:
        ell, stride = block['ell'],block['stride']
        assert stride == by_factor[ell]
        remaining = set(small)
        for step in block['reduction']['steps']:
            removed = set(step['removed'])
            assert len(removed) == len(step['removed']) and removed and removed <= remaining
            remaining -= removed
            H = lcm(6,*(periods[p] for p in remaining))
            costs = {p:lift_cost(p,gcd(H,periods[p]),stride%periods[p]) for p in removed}
            assert {int(k):Fraction(v) for k,v in step['costs'].items()} == costs
            total = sum(costs.values(),Fraction(0))
            assert total == Fraction(step['sum']) and total < 1
            min_slack = min(min_slack,1-total)
            lift_fractions += len(removed)
            group_steps += 1
        assert sorted(remaining) == block['reduction']['core']
        base = tuple((p,stride%periods[p]) for p in sorted(remaining))
        assert sorted(c['parity'] for c in block['parities']) == [0,1]
        by_stride[ell] = []
        for supplied in block['parities']:
            par, n, seed, span = (supplied[k] for k in ('parity','pairs','seed','span'))
            assert n == data['pairs_per_parity'] and supplied['cover'] == 0 and supplied['primes'] == len(base)
            key = (base,par,n,seed,span)
            if key not in finite:
                cols = [column(p,d,par,n,seed,span) for p,d in base]
                result = explore(cols,(1<<n)-1)
                assert result['cover'] is False, (ell,par)
                pairs_digest = sha256(''.join(f'{s} {t}\n' for s,t in samples(par,n,seed,span)).encode()).hexdigest()
                finite[key] = {'representative_ell':ell,'parity':par,'seed':seed,'span':span,
                    'sample_count':n,'pairs_sha256':pairs_digest,'columns':base,**result}
            by_stride[ell].append([finite[key]['representative_ell'],par])
    assert len(finite) == data['distinct_finite_searches']
    a,b = 0,1
    for _ in range(g):
        a,b = b,a+b
    divisors = {int(p):v for p,v in data['fib_gcd_factors'].items()}
    assert all(p in primes(p) and e>0 for p,e in divisors.items())
    assert prod(p**e for p,e in divisors.items()) == a == data['fib_gcd']
    largest = data['previous_minimum_largest']
    second = primes(2*bound)[len(small)+1]
    assert second == data['minimum_second_prime'] and largest in primes(largest) and max(divisors) < largest
    radical = prod(primes(89)[1:])*second*largest
    assert len(primes(89)[1:]) == 23 and 89 < second < largest and radical == data['minimum_odd_radical_given_25_primes']
    return {'input_sha256':sha256(raw).hexdigest(),'adversarial_finite_search':small_test(),
            'bound':bound,'stride_count':len(blocks),'stride_gcd':g,'fibonacci_stride_gcd':a,
            'small_primes':len(small),'lift_groups':group_steps,'lift_fractions_replayed':lift_fractions,
            'unique_lift_convolutions':lift_cost.cache_info().currsize,'least_strict_slack':str(min_slack),
            'minimum_second_prime':second,'minimum_largest_prime_assumed':largest,'minimum_odd_radical':radical,
            'finite_obligations':sum(map(len,by_stride.values())), 'stride_to_finite_case':by_stride,
            'finite_cases':list(finite.values())}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt',type=Path,nargs='?',default=default_receipt())
    print(json.dumps(audit(parser.parse_args().receipt),indent=2))
