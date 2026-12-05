"""Replay the same-order center-lag test on literal physical Rule 30 rows."""
from functools import lru_cache

from check_common_horizon import physical_rows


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


if __name__ == "__main__":
    print(replay(512, 256))
