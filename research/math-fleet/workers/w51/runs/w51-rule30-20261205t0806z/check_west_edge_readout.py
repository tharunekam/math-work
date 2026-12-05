"""Replay the same-order center-lag test on literal physical Rule 30 rows."""
from functools import lru_cache

from check_common_horizon import physical_rows, white_parity


def replay(last_age, longest_lag):
    horizon = last_age + longest_lag
    rows = physical_rows(horizon)

    def cell(age, site):
        return (rows[age] >> (horizon + site)) & 1

    @lru_cache(maxsize=None)
    def difference(age, length):
        start = age - length
        # Sample the full past ray and apply the first difference repeatedly.
        samples = sum(cell(start + i, i - length) << i for i in range(length + 1))
        for _ in range(length):
            samples ^= samples >> 1
        return samples & 1

    counts = {"pairs": 0, "interior": 0, "crossed": 0, "black_boundary": 0}
    for age in range(1, last_age + 1):
        length = 1 << (age.bit_length() - 1)
        first = difference(age, length)
        assert first == cell(age, 0)
        for lag in range(longest_lag + 1):
            end = age + lag
            earlier = end - length
            correction = cell(earlier, -length)
            second = difference(end, length)
            assert (first ^ second != correction) == (cell(end, 0) != cell(age, 0))
            if end < 2 * length:
                assert correction == 0
                counts["interior"] += 1
            else:
                depth = end - 2 * length
                assert 0 <= depth < lag
                assert correction == cell(earlier, -earlier + depth)
                counts["crossed"] += 1
            if end == 2 * length:
                assert correction == 1
                counts["black_boundary"] += 1
            counts["pairs"] += 1
    return counts


def fixed_anchors(largest_exponent):
    horizon = 2 << largest_exponent
    rows = physical_rows(horizon)
    reports = 0
    for exponent in range(1, largest_exponent + 1):
        length = 1 << exponent
        for offset in range(1, length + 1):
            start = length - offset
            first = white_parity(rows, horizon, -offset - 2, start, length)
            second = white_parity(rows, horizon, -offset, start + 1, length)
            age = 2 * length - offset
            assert first ^ second == (rows[age] >> horizon) & 1
            reports += 1
    return reports


if __name__ == "__main__":
    print(replay(512, 256))
    print(f"{fixed_anchors(10)} fixed-anchor predecessor reports passed")
