"""Independent finite sanity check of the actual spatial/time coordinates."""
import json


def main():
    maximum = 700
    origin = maximum + 2
    checks = []
    for rule in (30, 90):
        rows = [1 << origin]
        for _ in range(maximum):
            x = rows[-1]
            rows.append((x << 1) ^ ((x | (x >> 1)) if rule == 30 else (x >> 1)))
        if rule == 90:
            assert all((x >> origin) & 1 == 0 for x in rows[1:])
        n = 0
        sampled = None
        for p in (1, 2, 5, 19):
            for j in range(1, 8):
                h = 2**j
                for a in (2*h, 2*h+1, 3*h+11):
                    peak = (0, None)
                    for t in range(a, a+h):
                        lo, hi = origin-t-p, origin-t-p+2*h-2
                        assert 0 <= lo <= hi < origin
                        delta = (rows[t] ^ rows[t+p]) >> lo
                        count = (delta & ((1 << (2*h-1))-1)).bit_count()
                        if count > peak[0]:
                            peak = (count, t)
                    assert 2*peak[0] >= j+2
                    n += 1
                    if (p,j,a) == (5,4,32):
                        sampled = {"window": [32,47], "lag": 5,
                                   "first_peak_age": peak[1], "peak": peak[0]}
        checks.append({"rule": rule, "tested_windows": n, "sample": sampled})
    print(json.dumps({"check": "finite coordinate sanity only",
                      "center_nonperiodicity_inferred": False, "results": checks}, indent=2))


if __name__ == "__main__":
    main()
