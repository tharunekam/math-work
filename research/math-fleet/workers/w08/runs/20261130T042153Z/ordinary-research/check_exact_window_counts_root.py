"""Independent least-significant-digit verification of exact local window counts.

The author's implementation reverses the carry path from the most significant
digit and uses a tight flag. Here carries travel forward from the least
significant digit, and each new higher digit replaces the comparison relation
when unequal. No author implementation is imported.
"""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
AUDIT = HERE / 'EXACT_SMALL_PRIME_WINDOW_COUNTS.json'
AUDIT_SHA = '07a75f4f246a421803f0e23d78f48cdc12260934d73af06bee4a9dbf584a4d87'


def factorial_v(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def central_v(n, p):
    return factorial_v(2 * n, p) - 2 * factorial_v(n, p)


@lru_cache(None)
def histogram(bound, p, incoming, unit):
    assert bound >= 0
    digits = []
    q = bound
    while q:
        q, a = divmod(q, p)
        digits.append(a)
    if not digits:
        digits = [0]
    states = {(incoming, 0, 0): 1}
    for position, bound_digit in enumerate(digits):
        nxt = defaultdict(int)
        for (carry, relation, count), ways in states.items():
            for digit in range(1 if position == 0 and unit else 0, p):
                outgoing = (2 * digit + carry) // p
                new_relation = relation if digit == bound_digit else (-1 if digit < bound_digit else 1)
                nxt[outgoing, new_relation, count + outgoing] += ways
        states = nxt
    result = [0] * (len(digits) + 1)
    for (_, relation, count), ways in states.items():
        if relation <= 0:
            result[count] += ways
    assert sum(result) == (bound - bound // p if unit else bound + 1)
    return tuple(result)


def h(bound, p, incoming, unit, threshold):
    if bound < 0 or threshold <= 0:
        return 0
    digit_count, power = 1, p
    while power <= bound:
        digit_count, power = digit_count + 1, power * p
    if threshold > digit_count:
        return bound - bound // p if unit else bound + 1
    return sum(histogram(bound, p, incoming, unit)[:threshold])


def local_count(width, height, p):
    cutoff, period = 1, p
    while period < width:
        cutoff, period = cutoff + 1, period * p
    low = sum(h((height - r) // period, p, 2 * r // period, False,
                factorial_v(r, p) - factorial_v(r - width, p) - central_v(r, p))
              for r in range(width, period))
    high = 0
    exponent, power = cutoff, period
    while power <= height:
        for offset in range(width):
            threshold = (exponent + factorial_v(offset, p)
                         + factorial_v(width - 1 - offset, p) - central_v(offset, p))
            high += h((height - offset) // power, p, 2 * offset // power, True, threshold)
        exponent, power = exponent + 1, power * p
    return dict(prime=p, cutoff_exponent=cutoff, cutoff_prime_power=period,
                failure_count_small_max_valuation=low,
                failure_count_large_max_valuation=high,
                exact_local_failure_count=low + high)


def main():
    raw = AUDIT.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == AUDIT_SHA
    author = json.loads(raw)
    # Small checks target this independent comparison automaton, including the
    # final carry and zero, before the four large-height records are compared.
    checked = 0
    for p in (2, 3, 17):
        for bound in (0, 1, p - 1, p, p * p + 2):
            for incoming in (0, 1):
                for unit in (False, True):
                    prediction = histogram(bound, p, incoming, unit)
                    actual = [0] * len(prediction)
                    for n in range(bound + 1):
                        if unit and n % p == 0:
                            continue
                        correction, z = 0, 2 * n + 1
                        while z % p == 0:
                            correction, z = correction + 1, z // p
                        actual[central_v(n, p) + incoming * correction] += 1
                    assert prediction == tuple(actual)
                    checked += 1
    records = []
    for entry in author['finite_height_certificates']:
        rows = [local_count(entry['width'], entry['height'], r['prime'])
                for r in entry['local_records']]
        assert rows == entry['local_records']
        uncapped = sum(r['exact_local_failure_count'] for r in rows)
        union = min(entry['interval_size'], uncapped)
        assert union == entry['small_prime_union_bound']
        assert uncapped == entry['uncapped_sum_of_exact_local_counts']
        records.append(dict(width=entry['width'], height=entry['height'],
                            exact_local_records=rows, union_bound=union))
        print(json.dumps(dict(height=entry['height'], union_bound=union)), flush=True)
    report = dict(status='independent_exact_integer_local_counts_passed', reviewer='/root',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  author_audit_sha256=AUDIT_SHA,
                  method='Forward least-significant-digit carries and higher-digit comparison overwrite; no author code imported',
                  comparison_automaton_checks=checked,
                  independently_verified_local_counts=sum(len(r['exact_local_records']) for r in records),
                  mathematical_review=dict(exhaustive_disjoint_residue_split=True,
                      exact_high_valuation_cost=True, both_incoming_states_preserved=True,
                      unit_condition_enforces_exact_valuation=True,
                      inclusive_height_and_lower_endpoint_checked=True,
                      cross_prime_sum_is_only_a_union_bound=True),
                  certificates=records,
                  scope='Exact single-prime counts and a union upper budget; no Lean verification or simultaneous-governor lower bound.')
    out = HERE / 'EXACT_WINDOW_COUNTS_ROOT_REVIEW.json'
    out.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(dict(status=report['status'], output_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
                          histogram_cache=histogram.cache_info()._asdict())))


if __name__ == '__main__':
    main()
