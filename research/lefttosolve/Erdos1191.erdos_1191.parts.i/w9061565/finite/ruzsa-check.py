"""Check a ruler by algebraically decoding differences between its Ruzsa core marks."""
import argparse
from fractions import Fraction
import hashlib
from math import gcd, isqrt
import json
from pathlib import Path


def verify(marks, horizon, prime, generator, multiplier, rotation):
    if len(marks) != 2**horizon+1 or marks != sorted(set(marks)) or marks[0] < 0:
        raise ValueError("Expected a strictly increasing natural ruler of the stated length")
    if prime < 3 or any(prime % n == 0 for n in range(2, isqrt(prime)+1)):
        raise ValueError("The modulus must be prime")
    order = prime-1
    period = prime*order
    if gcd(multiplier, period) != 1:
        raise ValueError("Affine multiplier must be a unit modulo p(p-1)")
    undo = pow(multiplier, -1, period)
    powers = [pow(generator,j,prime) for j in range(order)]
    logs = {v:j for j,v in enumerate(powers)}
    if set(logs) != set(range(1,prime)):
        raise ValueError("Generator does not enumerate the multiplicative group")
    inverse_slopes = [0] + [pow(v-1,-1,prime) for v in powers[1:]]
    core = {}
    exceptions = []
    for x in marks:
        e = (x+rotation)*undo
        j = e % order
        if e % prime == powers[j] and j not in core:
            core[j] = x
        else:
            exceptions.append(x)

    def represented_in_core(z):
        v = z*undo % prime
        d = z*undo % order
        if d == 0 or v == 0:
            return False
        # In the field, v = g^(j+d) - g^j = g^j (g^d-1).
        j = logs[v*inverse_slopes[d] % prime]
        a, b = core.get(j), core.get((j+d) % order)
        return a is not None and b is not None and b-a == z

    special = set()
    exception_set = set(exceptions)
    for x in exceptions:
        for y in marks:
            if x == y or (y in exception_set and y < x):
                continue
            z = abs(x-y)
            if z in special:
                raise ValueError(f"Repeated exceptional difference {z}")
            if represented_in_core(z):
                raise ValueError(f"Exceptional difference {z} is also represented in the core")
            special.add(z)
    core_pairs = len(core)*(len(core)-1)//2
    if len(special)+core_pairs != len(marks)*(len(marks)-1)//2:
        raise ValueError("Pair count does not match the ruler")
    ratios = [Fraction(marks[2**k], (k+1)*4**k) for k in range(horizon+1)]
    return {"horizon":horizon, "prime":prime, "generator":generator,
            "multiplier":multiplier, "rotation":rotation, "marks":len(marks),
            "core_marks":len(core), "exceptional_marks":len(exceptions),
            "core_pairs_covered_by_algebra":core_pairs,
            "exceptional_differences_checked":len(special),
            "maximum_ratio":str(max(ratios)), "binding_k":ratios.index(max(ratios))}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("marks", type=Path)
    for k in ["horizon","prime","generator","multiplier","rotation"]:
        p.add_argument(k, type=int)
    args = p.parse_args()
    raw = args.marks.read_bytes()
    result = verify(list(map(int, raw.split())), args.horizon, args.prime,
                    args.generator, args.multiplier, args.rotation)
    result["marks_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(result, indent=2))
