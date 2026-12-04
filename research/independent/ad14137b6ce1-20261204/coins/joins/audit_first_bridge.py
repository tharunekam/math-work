"""Independent universal first-offset recurrence using spare-indexed score arrays."""
from functools import cache
from itertools import product
from pathlib import Path
import hashlib
import json


SPARE = 4
SCORE = 7
ABSENT = 0
SIZE = 4 * (SPARE + 1)


def capacity(d):
    if d <= 2:
        return d
    if d < 7:
        return 2
    if d == 7:
        return 3
    if d < 15:
        return 4
    if d < 19:
        return 5
    return max(6, (d - 1) // 3)


def index(sign, carry, spare):
    return ((sign < 0) * 2 + carry) * (SPARE + 1) + spare


def insert(a, sign, carry, spare, score):
    # Array entry is the highest witnessed score with AT LEAST this spare.
    if spare < 0 or score < -SCORE:
        return
    coded = min(SCORE, score) + SCORE + 1
    for r in range(min(spare, SPARE) + 1):
        i = index(sign, carry, r)
        a[i] = max(a[i], coded)


def initial(merged):
    a = bytearray(SIZE)
    # A top ordinary +1 leaves incoming carry 0. A paid terminal bit
    # with ordinary top digit zero leaves incoming carry 1.
    for carry, plus in ((0, 1), (1, int(not merged))):
        for sign in (1, -1):
            insert(a, sign, carry, 1 - (plus if sign == 1 else 0), sign * plus)
    return bytes(a)


@cache
def digit(profile, bit, inc):
    out = bytearray(SIZE)
    for sign, upper, spare in product((1, -1), (0, 1), range(SPARE + 1)):
        coded = profile[index(sign, upper, spare)]
        if coded == ABSENT:
            continue
        old_score = coded - SCORE - 1
        for lower in (0, 1):
            signed = bit + lower - 2 * upper
            if abs(signed) <= 1:
                delta = sign * signed
                insert(out, sign, lower, spare + inc - int(delta > 0), old_score + delta)
    return bytes(out)


def reaches_end(profile):
    return any(profile[index(sign, 0, 0)] >= SCORE + 1 for sign in (1, -1))


def hardest(profiles):
    minimal = []
    for p in sorted(set(profiles), key=sum):
        if not any(all(a <= b for a, b in zip(q, p)) for q in minimal):
            minimal.append(p)
    return frozenset(minimal)


def replay(merged):
    states = frozenset({initial(merged)})
    assert all(map(reaches_end, states))  # odd word of width one
    peak = 1
    phases = {}
    for d in range(2, 101):
        # From depth 23 on, the increment sequence repeats every three.
        if d >= 23:
            key = (d % 3, states)
            if key in phases:
                return {"earlier_depth": phases[key], "later_depth": d, "peak_profiles": peak}
            phases[key] = d
        inc = capacity(d) - capacity(d - 1)
        assert inc in (0, 1)
        assert all(reaches_end(digit(p, 1, inc)) for p in states), d
        states = hardest(digit(p, bit, inc) for p in states for bit in (0, 1))
        peak = max(peak, len(states))
    raise ValueError("No recurrent phase was reached")


if __name__ == "__main__":
    both = {"unmerged": replay(False), "merged_2B": replay(True)}
    assert both["unmerged"] == {"earlier_depth": 71, "later_depth": 74, "peak_profiles": 141}
    assert both["merged_2B"] == {"earlier_depth": 68, "later_depth": 71, "peak_profiles": 176}
    both["source_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(both, indent=2))
