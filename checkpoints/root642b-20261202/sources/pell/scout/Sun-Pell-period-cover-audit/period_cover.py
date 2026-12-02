"""Test necessary finite index constraints for a common-period Pell cover."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path
import time

from sympy import divisors, factorint, isprime


def consecutive_pell(index):
    current, following = 0, 1
    for _ in range(index):
        current, following = following, current + 2 * following
    return current, following


def even_period_content(length):
    if length < 2 or length % 2:
        raise ValueError('The common state period must be positive and even.')
    half = length // 2
    current, following = consecutive_pell(half)
    content = 2 * (current if half % 2 == 0 else following - current)
    last, next_value = consecutive_pell(length)
    assert math.gcd(last, next_value - 1) == content
    return content


@lru_cache(None)
def small_prime_factors(value, limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    odd_factors = []
    for prime in range(2, limit + 1):
        if not sieve[prime]:
            continue
        if prime * prime <= limit:
            count = (limit - prime * prime) // prime + 1
            sieve[prime * prime : limit + 1 : prime] = bytes(count)
        if value % prime:
            continue
        while value % prime == 0:
            value //= prime
        if prime > 2:
            odd_factors.append(prime)
        if value == 1:
            break
    return tuple(odd_factors), value


@lru_cache(None)
def certify_prime(value):
    if value < 10_000:
        return value >= 2 and all(value % d for d in range(2, math.isqrt(value) + 1))
    if not isprime(value):
        return False  # Used only to reject. Acceptance uses the checks below.
    proved_factor = 1
    for base_prime, exponent in factorint(value - 1, limit=5000).items():
        prime, exponent = int(base_prime), int(exponent)
        prime_power = prime ** exponent
        if (value - 1) % prime_power or not certify_prime(prime):
            continue
        for witness in range(2, 66):
            if pow(witness, value - 1, value) != 1:
                continue
            if math.gcd(pow(witness, (value - 1) // prime, value) - 1, value) == 1:
                proved_factor *= prime_power
                break
    return (value - 1) % proved_factor == 0 and proved_factor ** 2 > value


@lru_cache(None)
def refine_cofactor(length, value):
    blocks = [value] if value > 1 else []
    for subperiod in divisors(length):
        if subperiod % 2 or subperiod == length:
            continue
        content = even_period_content(subperiod)
        next_blocks = []
        for block in blocks:
            shared = math.gcd(content, block)
            next_blocks.extend(part for part in (shared, block // shared) if part > 1)
        blocks = next_blocks
    primes = []
    for block in blocks:
        candidates = factorint(block, limit=5000) if block.bit_length() <= 140 else [block]
        for candidate in candidates:
            prime = int(candidate)
            if prime not in primes and certify_prime(prime):
                primes.append(prime)
    remaining = value
    for prime in primes:
        assert remaining % prime == 0
        while remaining % prime == 0:
            remaining //= prime
    return primes, remaining


def state_period(prime, length):
    values = []
    current, following = 0, 1
    for _ in range(length):
        values.append(current)
        current, following = following, (current + 2 * following) % prime
        if (current, following) == (0, 1):
            break
    assert (current, following) == (0, 1) and length % len(values) == 0
    return values


def sample_shifts(length, parity, sample_size):
    values = []
    current, following = 0, 1
    for _ in range(min(length, sample_size)):
        values.append(current)
        current, following = following, current + 2 * following
    selected = {}
    for s, first in enumerate(values):
        if s % 2 == parity:
            continue
        for t, second in enumerate(values):
            selected.setdefault(first + 2 * second, (s, t))
    return selected


def integer_floor_log(value, base):
    result = 0
    while value >= base:
        value //= base
        result += 1
    return result


def maximum_hits(buckets, remaining):
    best = 0
    for _, mask in buckets:
        # Buckets are sorted by cardinality before any rows are removed.
        if mask.bit_count() <= best:
            break
        best = max(best, (mask & remaining).bit_count())
    return best


def run(length, parity, sample_size, trial_cap, seconds, node_limit, dual=False):
    started = time.monotonic()
    content = even_period_content(length)
    small, cofactor = small_prime_factors(content, trial_cap)
    primes = list(small)
    if 1 < cofactor < (trial_cap + 1) ** 2:
        # Every prime divisor of this cofactor exceeds the trial bound.
        primes.append(cofactor)
        cofactor = 1
    certified, cofactor = refine_cofactor(length, cofactor)
    primes = sorted(primes + certified)
    sample = sample_shifts(length, parity, sample_size)
    rows = list(sample.values())
    row_count = len(rows)
    unknown_primes = integer_floor_log(cofactor, trial_cap + 1)
    unknown_collisions = 0
    if cofactor > 1:
        for first, second in combinations(sample, 2):
            shared = math.gcd(cofactor, first - second)
            unknown_collisions += integer_floor_log(shared, trial_cap + 1)
    unknown_capacity = unknown_primes + unknown_collisions
    choices = []
    for prime in primes:
        residues = state_period(prime, length)
        period = len(residues)
        groups = {}
        for index, (s, t) in enumerate(rows):
            residue = (residues[s % period] + 2 * residues[t % period]) % prime
            groups[residue] = groups.get(residue, 0) | (1 << index)
        buckets = sorted(groups.items(), key=lambda item: -item[1].bit_count())
        choices.append((prime, buckets))
    choices.sort(key=lambda choice: -choice[1][0][1].bit_count())
    initial_capacity = unknown_capacity + sum(buckets[0][1].bit_count() for _, buckets in choices)
    visits = 0
    terminal_depths = Counter()
    sample_solution = None
    dual_check = None
    dual_attempts = 0
    dual_rejections = 0
    if dual:
        from dual_capacity import certifier
        dual_check = certifier(choices, row_count, unknown_capacity)

    def visit(depth, remaining, path):
        nonlocal visits, sample_solution, dual_attempts, dual_rejections
        visits += 1
        if visits > node_limit or (visits % 256 == 0 and time.monotonic() - started > seconds):
            raise TimeoutError
        needed = remaining.bit_count()
        if needed <= unknown_capacity:
            sample_solution = path
            return True  # Unidentified factors receive their complete capacity allowance.
        capacity = unknown_capacity + sum(maximum_hits(b, remaining) for _, b in choices[depth:])
        if capacity < needed:
            terminal_depths[depth] += 1
            return False
        if dual_check is not None and depth <= 2 and dual_attempts < 32:
            dual_attempts += 1
            if dual_check(depth, remaining):
                dual_rejections += 1
                terminal_depths[depth] += 1
                return False
        prime, buckets = choices[depth]
        projected = [(residue, mask & remaining) for residue, mask in buckets]
        projected.sort(key=lambda item: -item[1].bit_count())
        for residue, hit in projected:
            if hit and visit(depth + 1, remaining ^ hit, path + [(prime, residue)]):
                return True
        if not any(hit for _, hit in projected):
            return visit(depth + 1, remaining, path + [(prime, 0)])
        return False

    try:
        feasible = visit(0, (1 << row_count) - 1, [])
        status = 'UNREJECTED_ON_SAMPLE' if feasible else 'NO_COMPLETE_COVER_WITH_PERIOD'
    except TimeoutError:
        status = 'RESOURCE_BOUND_REACHED'
    return {
        'length': length, 'n_parity': parity, 'sample_size': sample_size,
        'trial_cap': trial_cap, 'seconds': seconds, 'node_limit': node_limit,
        'g_bits': content.bit_length(), 'known_primes': primes, 'unfactored_cofactor': str(cofactor),
        'unknown_prime_count_bound': unknown_primes, 'unknown_collision_bound': unknown_collisions,
        'unknown_capacity_bound': unknown_capacity, 'filtered_sample_rows': row_count,
        'initial_sum_max': initial_capacity, 'search_status': status, 'dual_attempts': dual_attempts,
        'dual_rejections': dual_rejections, 'visited': visits, 'terminals_by_depth': dict(terminal_depths),
        'solution_on_sample': sample_solution, 'elapsed': round(time.monotonic() - started, 3),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--periods', type=int, nargs='+', required=True)
    parser.add_argument('--sample', type=int, default=30)
    parser.add_argument('--trial-cap', type=int, default=100_000)
    parser.add_argument('--parities', type=int, nargs='+', default=[0, 1], choices=[0, 1])
    parser.add_argument('--dual', action='store_true')
    parser.add_argument('--seconds', type=int, default=12)
    parser.add_argument('--nodes', type=int, default=2_000_000)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if not __debug__ or args.sample < 2 or args.trial_cap < 2 or args.nodes < 1 or args.seconds < 1:
        raise SystemExit('Enable assertions and supply valid positive experiment bounds.')
    with args.output.open('w') as output:
        for length in args.periods:
            for parity in args.parities:
                record = run(length, parity, args.sample, args.trial_cap, args.seconds, args.nodes, args.dual)
                print(json.dumps(record), file=output, flush=True)
                print(length, parity, record['search_status'], record['visited'], record['elapsed'], flush=True)


if __name__ == '__main__':
    main()
