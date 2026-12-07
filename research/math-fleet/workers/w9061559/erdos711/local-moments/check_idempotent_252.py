"""Verify the idempotent counterexample at n=252 by ordinary division."""
import json
from math import lcm


N = 252
ONES = {2, 3, 11, 47}
ROWS = [105, 120, 144, 168, 175, 176, 180, 200, 204, 208,
        210, 216, 220, 225, 228, 235, 240, 250, 252]


def idempotent():
    period = lcm(*range(1, N+1))
    start = 0
    for prime in ONES:
        power = prime
        while power * prime <= N:
            power *= prime
        cofactor = period // power
        start += cofactor * pow(cofactor, -1, power)
    start %= period
    assert (start*start-start) % period == 0
    return start, period


def distinct_multiples(start, width):
    owner = {}

    def assign(row, seen):
        for y in range(row-start % row, width+1, row):
            if y in seen:
                continue
            seen.add(y)
            if y not in owner or assign(owner[y], seen):
                owner[y] = row
                return True
        return False

    for d in range(N, 0, -1):
        if not assign(d, set()):
            return None
    slots = {d: y for y, d in owner.items()}
    assert len(set(slots.values())) == N
    assert all(1 <= slots[d] <= width and (start+slots[d]) % d == 0
               for d in range(1, N+1))
    return [slots[d] for d in range(1, N+1)]


start, period = idempotent()
neighbors = sorted({y for d in ROWS for y in range(1,525) if (start+y) % d == 0})
assert neighbors == [35,95,119,125,140,143,175,215,245,287,323,335,350,351,375,395,431,455]
assert len(neighbors) == 18 < len(ROWS) == 19
assignment = distinct_multiples(start,525)
assert assignment is not None
print(json.dumps({"n":N,"period":str(period),"shift":str(start),"prime_power_components_equal_to_one":sorted(ONES),
                  "deficient_width":524,"rows":ROWS,"relative_neighbors":neighbors,
                  "smallest_width_for_this_shift":525,"relative_slots_by_row_at_525":assignment},indent=2))
