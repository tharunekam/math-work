"""Check the four physical erasures against the frozen correction table."""
from functools import lru_cache

from check_common_horizon import physical_rows, white_parity


def replay(max_h):
    horizon = (2 << max_h) + max_h + 1
    rows = physical_rows(horizon)

    def cell(t, x):
        return (rows[t] >> (horizon + x)) & 1

    @lru_cache(maxsize=None)
    def observation(t, h):
        length = 1 << h
        start = t - length
        anchor = 2 * start - t - 2
        return (white_parity(rows, horizon, anchor, start, length) ^
                white_parity(rows, horizon, anchor + 2, start + 1, length))

    table = [cell((1 << r) + r, -(1 << r)) for r in range(max_h + 1)]
    interior = boundary = mismatches = 0
    for h in range(1, max_h + 1):
        length = 1 << h
        for t in range(length, 2 * length):
            for p in range(1, h + 2):
                index = t + p - 2 * length
                if index < 0:
                    correction = 0
                    interior += 1
                else:
                    assert index < p
                    correction = table[index]
                    boundary += 1
                measured = observation(t, h) ^ observation(t + p, h)
                mismatch = cell(t + p, 0) != cell(t, 0)
                assert (measured != correction) == mismatch, (t, p, h)
                mismatches += mismatch
    return {"interior_checks": interior, "boundary_checks": boundary, "actual_mismatches": mismatches}


if __name__ == "__main__":
    print(replay(10))
