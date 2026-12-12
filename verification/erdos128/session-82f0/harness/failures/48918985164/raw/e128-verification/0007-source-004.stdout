"""Adaptive balanced-base packed Bareiss, checked against the literal oracle.

Session sess-20261211-2255-82f0. Bounds select wider coefficient digits
before an update could carry across them. Widening is infrequent; each
ordinary row update remains a single packed integer expression. These are
candidate data computations only, never an unchecked mathematical oracle.
"""
from pathlib import Path
from functools import reduce
from math import gcd
import hashlib
import json
import time

HERE = Path(__file__).resolve().parent


def head(base, value):
    return (value + base // 2) % base - base // 2


def tail(base, value):
    return (value - head(base, value)) // base


def pack(base, row):
    result = 0
    for value in reversed(row):
        assert abs(value) < base // 2
        result = value + base * result
    return result


def rebase(count, old, new, value):
    digits = []
    for _ in range(count):
        digit = head(old, value)
        digits.append(digit)
        value = (value - digit) // old
    assert value == 0
    return pack(new, digits)


def solve(matrix, count, full_mirror=False):
    base = 1 << 32
    rows = [(pack(base, row), max(map(abs, row))) for row in matrix]
    assert all(bound * 2 < base for _, bound in rows)
    original = [row[:] for row in matrix] if full_mirror else None
    upper = []
    previous = 1
    row_updates = 0
    rebase_digits = 0
    largest_encoded_bits = max(abs(x).bit_length() for x, _ in rows)
    largest_digit = 0
    widenings = []
    for step in range(count):
        which = next(i for i, (row, _) in enumerate(rows) if head(base, row))
        pivot, pivot_bound = rows.pop(which)
        diagonal = head(base, pivot)
        upper.append((base, pivot))
        bounds = [(abs(diagonal) * bound + abs(head(base, row)) * pivot_bound) // abs(previous)
                  for row, bound in rows]
        new_base = base
        while new_base <= 2 * max(bounds, default=0):
            new_base *= new_base
        if new_base != base:
            digits = count + 1 - step
            pivot = rebase(digits, base, new_base, pivot)
            rows = [(rebase(digits, base, new_base, row), bound) for row, bound in rows]
            rebase_digits += digits * (len(rows) + 1)
            widenings.append({'step': step, 'from_bits': base.bit_length() - 1,
                              'to_bits': new_base.bit_length() - 1})
            base = new_base
        lower = []
        if original is not None:
            mirror_pivot = original.pop(which)
            assert mirror_pivot[0] == diagonal
            mirror_lower = []
        for i, ((row, _), bound) in enumerate(zip(rows, bounds)):
            left = head(base, row)
            numerator = diagonal * row - left * pivot
            assert numerator % previous == 0
            updated = numerator // previous
            assert updated % base == 0
            updated //= base
            row_updates += 1
            lower.append((updated, bound))
            largest_encoded_bits = max(largest_encoded_bits, abs(updated).bit_length())
            if original is not None:
                old = original[i]
                assert old[0] == left
                new = []
                for value, top in zip(old[1:], mirror_pivot[1:]):
                    z = diagonal * value - left * top
                    assert z % previous == 0
                    v = z // previous
                    assert abs(v) <= bound and abs(v) < base // 2
                    largest_digit = max(largest_digit, abs(v))
                    new.append(v)
                assert pack(base, new) == updated
                mirror_lower.append(new)
        rows = lower
        if original is not None:
            original = mirror_lower
        previous = diagonal
    den = abs(head(*upper[-1]))
    assert den > 0
    values = []
    for base, row in reversed(upper):
        diagonal = head(base, row)
        cursor = tail(base, row)
        dot = 0
        for value in values:
            dot += head(base, cursor) * value
            cursor = tail(base, cursor)
        rhs = head(base, cursor)
        right = den * rhs - dot
        assert diagonal and right % diagonal == 0
        value = right // diagonal
        assert value >= 0
        values.insert(0, value)
    common = reduce(gcd, values, den)
    return den // common, [value // common for value in values], {
        'packed_row_updates': row_updates,
        'rebase_digits': rebase_digits,
        'widenings': widenings,
        'largest_encoded_bits': largest_encoded_bits,
        'largest_actual_digit_bits': largest_digit.bit_length(),
        'every_division_exact': True,
        'every_intermediate_digit_checked': full_mirror,
    }


def main():
    oracle_raw = (HERE / 'bareiss-probe-leaf-28.json').read_bytes()
    assert hashlib.sha256(oracle_raw).hexdigest() == '859fcc4e63fdacc18baf43fe4718ce042868482b1a00feba14ddbfa22a6d39f1'
    oracle = json.loads(oracle_raw)
    matrix, count = oracle['matrix'], oracle['variables']
    start = time.perf_counter()
    den, nums, stats = solve(matrix, count)
    fast_seconds = time.perf_counter() - start
    assert den == int(oracle['denominator'])
    assert nums == list(map(int, oracle['numerators']))
    start = time.perf_counter()
    checked_den, checked_nums, checked_stats = solve(matrix, count, full_mirror=True)
    mirror_seconds = time.perf_counter() - start
    assert (checked_den, checked_nums) == (den, nums)
    report = {
        'kind': 'ADAPTIVE_PACKED_INTEGER_BAREISS_SAME_ORACLE_PREFLIGHT',
        'session_id': 'sess-20261211-2255-82f0',
        'oracle_report_sha256': hashlib.sha256(oracle_raw).hexdigest(),
        'matrix_sha256': oracle['matrix_sha256'],
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'all_original_weights_identical': True,
        'every_packed_intermediate_matches_independent_scalar_list_bareiss': True,
        'fast_python_seconds': fast_seconds,
        'full_scalar_mirror_python_seconds': mirror_seconds,
        'scalar_elimination_updates': oracle['elimination_updates'],
        **checked_stats,
        'lean_acceptance': False,
        'kernel_runtime_tested': False,
    }
    output = HERE / 'adaptive-packed-bareiss-probe.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps(report), flush=True)
    print('report_sha256', hashlib.sha256(output.read_bytes()).hexdigest(), flush=True)


if __name__ == '__main__':
    main()
