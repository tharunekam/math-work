"""Verify the base-four construction on every row below 4**9.

Run python3 check_base_four.py from the script directory.
The only output is a deterministic JSON receipt.
"""

from array import array
from bisect import bisect_right
import hashlib
import json
from math import comb
from pathlib import Path
import sys


MAX_DIGITS = 9


def digit_words(digits, width):
    words = [0]
    for _ in range(width):
        words = [4 * value + digit for value in words for digit in digits]
    return words


def ordered_counts(members, limit):
    counts = array("I", [0]) * limit
    for i, x in enumerate(members):
        # Enumerate y <= x, counting both orders when the pair is off diagonal.
        stop = bisect_right(members, limit - 1 - x, 0, i + 1)
        for j in range(stop):
            counts[x + members[j]] += 1 if i == j else 2
    return counts


def main():
    limit = 4**MAX_DIGITS
    powers = [4**j for j in range(MAX_DIGITS)]
    u = digit_words((0, 1), MAX_DIGITS)
    shifted = {2 * v + e for v in u for e in powers if 2 * v + e < limit}
    members = sorted(set(u) | shifted)

    # Directly recognize U and V+E from the low and high bits of each digit.
    low_bits = (limit - 1) // 3
    mask = bytearray(n & (2 * low_bits) == 0 or (n & low_bits).bit_count() == 1
                     for n in range(limit))
    assert members == [n for n, present in enumerate(mask) if present]
    counts = ordered_counts(members, limit)

    # Compute the union of the two self-sum supports independently of counts.
    words = digit_words((0, 1, 2), MAX_DIGITS)
    self_sum = bytearray(limit)
    for w in words:
        self_sum[w] = 1
    for offset in {e + f for e in powers for f in powers}:
        for w in words:
            if 2 * w + offset >= limit:
                break
            self_sum[2 * w + offset] = 1

    scales = []
    exceptions = 0
    self_sum_rows = 0
    minimum_surplus = None
    for m in range(1, MAX_DIGITS + 1):
        upper = 4**m
        start = 0 if m == 1 else 4**(m - 1)
        k = m - 1
        for n in range(start, upper):
            r = counts[n]
            if n > 0:
                surplus = r - 2 * k
                assert surplus >= 0, (n, r, k)
                if minimum_surplus is None or surplus < minimum_surplus:
                    minimum_surplus = surplus
            if r != 2 * (k + 1):
                exceptions += 1
                assert self_sum[n], (n, r, k)
            self_sum_rows += self_sum[n]

        spike = (upper - 1) // 3
        direct = sum(mask[spike - x] for x in members if x <= spike)
        assert direct == counts[spike] and direct >= 2**m
        assert exceptions <= self_sum_rows <= (1 + m * m) * 3**m
        forced = 0
        if m >= 3:
            for z in range(upper // 2):
                # A 3-digit has both bits set in its base-four slot.
                if (z & (z >> 1) & low_bits).bit_count() == 2:
                    n = 2 * z
                    floor_log = (n.bit_length() - 1) // 2
                    assert counts[n] >= 2 * (floor_log + 1) + 2
                    forced += 1
            assert forced == 2 * comb(m - 1, 2) * 3**(m - 3)
        scales.append({
            "m": m,
            "rows_below": upper,
            "set_size_below": bisect_right(members, upper - 1),
            "exception_count_including_zero": exceptions,
            "self_sum_support_size": self_sum_rows,
            "exception_lower_bound_from_two_3_digits": forced,
            "proved_exception_bound": (1 + m * m) * 3**m,
            "min_positive_row_surplus_over_2k": minimum_surplus,
            "spike_n": spike,
            "spike_ordered_count": direct,
            "spike_lower_bound": 2**m,
        })

    assert counts.itemsize == 4
    if sys.byteorder != "little":
        counts.byteswap()
    receipt = {
        "command": "python3 check_base_four.py",
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "counts_sha256_little_endian_uint32": hashlib.sha256(counts).hexdigest(),
        "scales": scales,
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
