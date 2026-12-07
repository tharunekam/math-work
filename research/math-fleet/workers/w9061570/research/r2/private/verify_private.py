"""Replay a finite private-prime certificate for both original OeisA67599 families."""
import json
import math
import sys

def verify(packet):
    families = [(740, 136, 199, 2391), (35730, 12460, 83338, 83339)]
    width, count = packet["window"], packet["perSite"]
    start, period = int(packet["start"]), int(packet["step"])
    choices = packet["certificate"]
    assert width > 0 and count > 0 and start >= 2 and period > 0
    assert len(choices) == 2 * width * count
    for a, shift, slope, denom in families:
        assert (a * pow(10, shift, denom) + 1) % denom == 0
        assert pow(10, slope, denom) == 1
    seen = set()
    counts = [[0] * width for _ in families]
    checks = 0
    for row in choices:
        p = row["prime"]
        assert isinstance(p, int) and p > 1 and p not in seen
        assert all(p % d for d in range(2, math.isqrt(p) + 1))
        seen.add(p)
        found = []
        for tag, (a, shift, slope, denom) in enumerate(families):
            assert math.gcd(p, 10 * denom) == 1
            assert pow(10, slope * period, p) == 1
            first = a * pow(10, shift + slope * start, p) % p
            move = pow(10, slope, p)
            for offset in range(width):
                if (first + 1) % p == 0:
                    found.append((tag, offset))
                first = first * move % p
                checks += 1
        assert found == [(row["family"], row["offset"])]
        tag, offset = found[0]
        a, shift, slope, denom = families[tag]
        # Test exact quotient divisibility while retaining the original denominator.
        assert (a * pow(10, shift + slope * (start + offset), p * denom) + 1) % (p * denom) == 0
        counts[tag][offset] += 1
    assert counts == [[count] * width for _ in families]
    return {"sites": 2 * width, "distinct_private_primes": len(seen),
            "prime_site_checks": checks, "largest_prime": max(seen),
            "progression_digits": len(str(period))}

if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    with open(sys.argv[1], encoding="utf-8") as fh:
        print(json.dumps(verify(json.load(fh)), sort_keys=True))
