"""Packed integer row elimination, independently compared to leaf28's oracle.

Session sess-20261211-2255-82f0. A polynomial encoding allows an entire
Bareiss row update to use one integer expression. Balanced base digits
recover the individual coefficients. This is only a data computation;
the reconstructed weights still require the independent CheckLeaf proof.
No claim of kernel acceptance or runtime improvement follows from Python.
"""
from pathlib import Path
from functools import reduce
from fractions import Fraction
from math import gcd
import hashlib
import json
import time

HERE = Path(__file__).resolve().parent
BASE_BITS = 1024
BASE = 1 << BASE_BITS


def head(value):
    return (value + BASE // 2) % BASE - BASE // 2


def tail(value):
    first = head(value)
    assert (value - first) % BASE == 0
    return (value - first) // BASE


def pack(row):
    result = 0
    for value in reversed(row):
        assert abs(value) < BASE // 2
        result = value + BASE * result
    return result


def solve(matrix, count, full_mirror=False):
    rows = [pack(row) for row in matrix]
    original = [row[:] for row in matrix] if full_mirror else None
    upper = []
    previous = 1
    row_updates = 0
    largest_encoded_bits = max(abs(x).bit_length() for x in rows)
    largest_digit = 0
    for step in range(count):
        which = next(i for i, row in enumerate(rows) if head(row))
        pivot = rows.pop(which)
        diagonal = head(pivot)
        upper.append(pivot)
        lower = []
        if original is not None:
            mirror_pivot = original.pop(which)
            assert mirror_pivot[0] == diagonal
            mirror_lower = []
        for i, row in enumerate(rows):
            left = head(row)
            numerator = diagonal * row - left * pivot
            assert numerator % previous == 0
            updated = numerator // previous
            assert updated % BASE == 0
            updated //= BASE
            row_updates += 1
            lower.append(updated)
            largest_encoded_bits = max(largest_encoded_bits, abs(updated).bit_length())
            if original is not None:
                old = original[i]
                assert old[0] == left
                new = []
                for value, top in zip(old[1:], mirror_pivot[1:]):
                    z = diagonal * value - left * top
                    assert z % previous == 0
                    v = z // previous
                    assert abs(v) < BASE // 2
                    largest_digit = max(largest_digit, abs(v))
                    new.append(v)
                assert pack(new) == updated
                mirror_lower.append(new)
        rows = lower
        if original is not None:
            original = mirror_lower
        previous = diagonal
    den = abs(head(upper[-1]))
    assert den > 0
    values = []
    for row in reversed(upper):
        diagonal = head(row)
        cursor = tail(row)
        dot = 0
        for value in values:
            dot += head(cursor) * value
            cursor = tail(cursor)
        rhs = head(cursor)
        right = den * rhs - dot
        assert diagonal and right % diagonal == 0
        value = right // diagonal
        assert value >= 0
        values.insert(0, value)
    common = reduce(gcd, values, den)
    return den // common, [value // common for value in values], {
        'packed_row_updates': row_updates,
        'largest_encoded_bits': largest_encoded_bits,
        'largest_actual_digit_bits': largest_digit.bit_length(),
        'balanced_base_bits': BASE_BITS,
        'every_division_exact': True,
        'every_intermediate_digit_checked': full_mirror,
    }


def main():
    oracle_path = HERE / 'bareiss-probe-leaf-28.json'
    oracle_raw = oracle_path.read_bytes()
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
        'kind': 'PACKED_INTEGER_BAREISS_SAME_ORACLE_PREFLIGHT',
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
    output = HERE / 'packed-bareiss-probe.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps(report), flush=True)
    print('report_sha256', hashlib.sha256(output.read_bytes()).hexdigest(), flush=True)


if __name__ == '__main__':
    main()
