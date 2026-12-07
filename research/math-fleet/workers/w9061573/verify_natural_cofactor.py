"""Exact finite checks for the natural cofactor criterion."""
from fractions import Fraction
from itertools import accumulate
from math import gcd, lcm
from random import Random


def check_family(children, cutoff):
    ps = sorted({p for p, d, a in children})
    ds = sorted({d for p, d, a in children})
    parent_period = lcm(*ds)
    guards = {}
    hit_counts = {}
    for p in ps:
        group = sorted((d, a) for t, d, a in children if t == p)
        for z in range(parent_period):
            seen = set()
            qualifying = set()
            for d, a in group:
                if z % d != a % d:
                    continue
                b = a % p
                qualifying.add(b)
                if b not in seen:
                    guards[p, d, z] = True
                    seen.add(b)
            assert seen == qualifying
            hit_counts[p, z] = Fraction(len(seen), p)
    cumulative = {}
    for z in range(parent_period):
        increments = [sum(Fraction(int(guards.get((p, d, z), False)), p)
                          for p in ps) for d in ds]
        partials = list(accumulate(increments))
        assert sum(h for h, total in zip(increments, partials) if total <= cutoff) <= cutoff
        assert sum(increments) == sum(hit_counts[p, z] for p in ps)
        cumulative.update({(d, z): val for d, val in zip(ds, partials)})
    for p, d, a in children:
        # Larger parents can contain p, hence only the current local period matters.
        local = lcm(*(i for i in ds if i <= d))
        assert gcd(p * d, local) == d
        def good(z):
            return guards.get((p, d, z), False) and cumulative[d, z] <= cutoff
        parent = [z for z in range(parent_period) if z % d == a % d]
        conditional = Fraction(sum(good(z) for z in parent), len(parent))
        progression = [good((a + d * p * k) % parent_period) for k in range(1, local + 1)]
        assert Fraction(sum(progression), local) == conditional
    for n in range(1, 250):
        for p in ps:
            old = [d for t, d, a in children if t == p and n % (p*d) == a]
            if any(p*d <= n for d in old):
                assert p * min(old) <= n and guards[p, min(old), n % parent_period]
    return len(children)


if __name__ == "__main__":
    rng = Random(250013)
    pairs = [(p, d) for p in (2, 3, 5, 7, 11) for d in range(1, min(p, 6))]
    children_checked = 0
    for trial in range(160):
        selected = [(p, d, rng.randrange(p*d)) for p, d in pairs if rng.randrange(4)]
        children_checked += check_family(selected, Fraction(1 + trial % 9, 7))
    print(f"Passed 160 deterministic mixed-parent systems and {children_checked} periodic progression-guard identities")
