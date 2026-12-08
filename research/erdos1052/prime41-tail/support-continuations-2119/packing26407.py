"""Exact support-mask and prime-forcing certificates on both repeated-41/26407 arms.

Run with Python 3.10+; write the JSON printed on stdout to reproduce the receipt.
The finite sieve treats unresolved Fermat probable primes as possible support.
"""
from fractions import Fraction
from functools import lru_cache
from math import prod
import json

BASE = (3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191)
X = (26407, 131071, 166783, 524287)
Y = (26407, 131071, 262111, 524287, 524221, 671743, 4194271)
X_GROUP = (671743, 1048447, 1048573, 2096893, 4194271)
Y_GROUP = (10747903, 13520383, 13676287, 13770751, 16777183, 33554167)
SCALE, A, B, DEPTH = 10**18, 52, 10, 4
SMALL = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
         61, 67, 71, 73, 79, 83, 89, 97)


def ceildiv(n, d):
    return (n + d - 1) // d


@lru_cache(maxsize=None)
def factors(n):
    """Full trial division for the named vertices and their successors."""
    out = []
    d = 2
    while d*d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            out.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@lru_cache(maxsize=180000)
def certified_composite(n):
    if any(p < n and n % p == 0 for p in SMALL):
        return True
    return any(pow(b, n-1, n) != 1 for b in (2, 3, 5))


def euler(known):
    return prod(Fraction(p+1, p) for p in known)


def close_support(present, absent):
    """Close ordinary successors, reject obstruction, and provide an exact witness."""
    known = set(present)
    queue = list(present)
    source = {5: "binary"}
    while queue:
        p = queue.pop()
        assert factors(p) == ((p, 1),)
        if p in absent or (p not in BASE and p <= 18128):
            return None, {"reason": "excluded descendant", "prime": p}
        for t, e in factors(p+1):
            if t in (2, 41):
                continue
            if e != 1 or t in source:
                return None, {"reason": "ordinary multiplicity", "child": t, "parent": p}
            source[t] = p
            if t not in known:
                known.add(t)
                queue.append(t)
    R = euler(known)
    if R >= 2:
        return None, {"reason": "Euler excess", "numerator": R.numerator,
                      "denominator": R.denominator}
    return tuple(sorted(known)), None


@lru_cache(maxsize=256)
def leaf_box(t):
    return tuple(sorted((1 << a)*41**b*t-1 for a in range(1, A+1) for b in range(B)))


def pack(weights):
    """The least set-bit decomposition and a separate standard submask recurrence."""
    @lru_cache(maxsize=None)
    def first(m):
        if not m:
            return 0
        bit = m & -m
        best = first(m ^ bit)
        s = m
        while s:
            if s & bit:
                best = max(best, weights[s] + first(m ^ s))
            s = (s-1) & m
        return best

    # best[m] is the largest weight achievable using a subset of m.
    best = [0] * len(weights)
    for m in range(1, len(weights)):
        s = m
        while s:
            best[m] = max(best[m], weights[s] + best[m ^ s])
            s = (s-1) & m
    assert first(len(weights)-1) == best[-1]
    return best[-1]


def bounds(known, absent):
    R = euler(known)
    rn, rd = R.as_integer_ratio()
    # R(1+1/q)<2 for every outside q.
    floor = max(18128, rn // (2*rd-rn))
    anchors = tuple(q for q in known if q != 5 and all((p+1) % q for p in known))
    forbidden = set(known) | set(absent)
    M = min(floor, 250000)
    products = [1]
    for q in anchors:
        products.extend([q*t for t in products])
    assert 2**(A+1) > M and 41**B > M
    multipliers = sorted({x+1 for t in products if 2*t <= M
                         for x in leaf_box(t) if x+1 <= M})

    def unrestricted(q):
        return ceildiv(2*SCALE, q-1)

    def chain(q, num, den, remaining, used):
        if remaining == 0:
            return unrestricted(q)
        # For k>M, the rest of the chain costs at most 2/((M+1)(q-1)).
        best = ceildiv(2*SCALE, (M+1)*(q-1))
        for k in multipliers:
            p = k*q-1
            if unrestricted(p) <= best:
                break
            if p in forbidden or (p+1)*num >= 2*den*p or certified_composite(p):
                continue
            new = frozenset(t for t in anchors if k % t == 0)
            if used.isdisjoint(new):
                best = max(best, chain(p, num*(p+1), den*p, remaining-1, used | new))
        return min(unrestricted(q), ceildiv(SCALE, q-1) + best)

    weights = []
    for t in products:
        used = frozenset(q for q in anchors if t % q == 0)
        if t == 1:
            weight = ceildiv(4*SCALE*41, 40*2**A) + ceildiv(4*SCALE, 40*41**(B-1))
        else:
            weight = max(ceildiv(4*SCALE, 2**(A+1)*t), ceildiv(4*SCALE, 2*41**B*t))
        for q in leaf_box(t):
            if t != 1 and unrestricted(q) <= weight:
                break
            if q <= floor or q in forbidden or certified_composite(q):
                continue
            mass = chain(q, rn*(q+1), rd*q, DEPTH, used)
            weight = max(weight, mass) if t != 1 else weight+mass
        weights.append(weight)
    U = weights[0] + pack(weights)
    L = 1 - R*Fraction(2**64+1, 2**64)**2/2
    return {"reason": "packing" if U*L.denominator < SCALE*L.numerator else "unresolved",
            "upper_units": U, "lower_floor_units": (SCALE*L.numerator)//L.denominator,
            "remaining_prime_floor": floor, "anchor_count": len(anchors)}


def check_case(present, absent):
    known, failure = close_support(present, absent)
    return failure if failure else bounds(known, absent)


def classify(branch, group, survivors):
    tests = {}
    for mask in range(1 << len(group)):
        yes = tuple(p for i, p in enumerate(group) if mask >> i & 1)
        no = tuple(p for p in group if p not in yes)
        label = "".join(chr(65+i) for i in range(len(group)) if mask >> i & 1)
        tests[label] = check_case(BASE + branch + yes, no)
    assert sorted(k for k, case in tests.items() if case["reason"] == "unresolved") == sorted(survivors)
    return tests


def force_chain(branch, group, label, candidates):
    extra = tuple(p for i, p in enumerate(group) if chr(65+i) in label)
    absent = tuple(p for p in group if p not in extra)
    steps = []
    for q in candidates:
        assert factors(q) == ((q, 1),)
        result = check_case(BASE + branch + extra, absent + (q,))
        assert result["reason"] != "unresolved", (label, q, result)
        steps.append({"must_contain": q, "assuming_absence": result})
        extra += (q,)
    return steps

def split_refutation(present, absent, tree):
    """Check both possible statuses at an internal node; require a closed bound at each leaf."""
    if tree is None:
        proof = check_case(present, absent)
        assert proof["reason"] != "unresolved", (present, absent, proof)
        return proof
    p, yes, no = tree
    assert factors(p) == ((p, 1),)
    return {"split": p, "if_present": split_refutation(present+(p,), absent, yes),
            "if_absent": split_refutation(present, absent+(p,), no)}


if __name__ == "__main__":
    x_survivors = ("A", "BD", "AE", "BDE")
    y_survivors = ("ABCF", "ABDF", "ACDF", "ACDE", "BCDE")
    x_masks = classify(X, X_GROUP, x_survivors)
    y_masks = classify(Y, Y_GROUP, y_survivors)
    forced = {
        "ACDE": (177507853,),
        "ABCF": (85983067, 90424351, 108163063),
        "ABDF": (85983067, 90424351, 108163063),
        "ACDF": (69291967,),
        "BCDE": (90424351, 108163063, 440532991, 1762653631, 2147483647,
                 2242911067, 2258403163, 2751458011, 3524263927, 7414796863),
    }
    proofs = {m: force_chain(Y, Y_GROUP, m, qs) for m, qs in forced.items()}
    bcde = BASE + Y + tuple(Y_GROUP[i] for i in (1, 2, 3, 4)) + forced["BCDE"]
    bcde_absent = (Y_GROUP[0], Y_GROUP[5])
    extra_target = 14101229047
    bcde_extra = split_refutation(bcde, bcde_absent+(extra_target,),
                                  (1375555903, (11005767103, None, None), None))
    proofs["BCDE"].append({"must_contain": extra_target, "assuming_absence": bcde_extra})
    bcde += (extra_target,)
    # Refute absence of 1375555903 by an exhaustive four-leaf membership split.
    target = 1375555903
    tree = (1762431001, (11005767103, (14099448007, None, None), None), None)
    proof = split_refutation(bcde, bcde_absent+(target,), tree)
    proofs["BCDE"].append({"must_contain": target, "assuming_absence": proof})
    bcde += (target,)
    removed = 11005767103
    reject = split_refutation(bcde+(removed,), bcde_absent, None)
    proofs["BCDE"].append({"must_omit": removed, "assuming_presence": reject})
    target = 46297267711
    proof = split_refutation(bcde, bcde_absent+(removed, target), None)
    proofs["BCDE"].append({"must_contain": target, "assuming_absence": proof})
    x_forced = force_chain(X, X_GROUP, "BD", (10747903, 13520383, 13770751, 16777183))
    outside = check_case(BASE+X+(1048573,), ())
    assert outside["reason"] == "packing"
    for group in (X_GROUP, Y_GROUP):
        assert all(factors(p) == ((p, 1),) for p in group)
    record = {"units_per_one": SCALE, "rectangle_a_max": A, "rectangle_b_exclusive": B,
              "chain_depth": DEPTH, "base_support": BASE,
              "X": {"initial": X, "group": X_GROUP, "surviving_masks": x_survivors,
                    "all_masks": x_masks, "forced_under_BD": x_forced,
                    "contradiction_if_1048573_present": outside},
              "Y": {"initial": Y, "group": Y_GROUP, "surviving_masks": y_survivors,
                    "all_masks": y_masks, "further_forced": proofs}}
    print(json.dumps(record, indent=2, sort_keys=True))
