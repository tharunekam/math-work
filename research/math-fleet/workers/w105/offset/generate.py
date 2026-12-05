"""Construct a representable n whose restricted-square sum always exceeds B."""
import argparse
from collections import Counter
from itertools import count
import json
from math import isqrt


def powers(base, cutoff):
    value = 1
    while value <= cutoff:
        yield value
        value *= base


def inert_primes(start):
    for p in count(start + (3 - start) % 4, 4):
        if p >= 3 and all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def greedy_residue(prime, offset, remaining):
    """Choose the least attainable residue among those covering most offsets."""
    p = prime
    square = p * p
    by_prime = Counter(s % p for s in remaining)
    by_square = Counter(s % square for s in remaining)
    greatest = 0
    best = None
    for residue in range(square):
        if (residue - offset) % p == 0 and (residue - offset) % square:
            continue
        score = by_prime[residue % p] - by_square[residue]
        if score > greatest:
            best, greatest = residue, score
    return best


def local_pair(p, difference):
    """Lift one nonzero coordinate of a norm representation modulo p."""
    square = p * p
    target = difference % square
    if target == 0:
        return 0, 0
    roots = {j * j % p: j for j in range((p + 1) // 2)}
    for x in range((p + 1) // 2):
        y = roots.get((target - x * x) % p)
        if y is None:
            continue
        correction = (target - x * x - y * y) // p
        if x:
            x += p * (correction * pow(2 * x, -1, p) % p)
        else:
            y += p * (correction * pow(2 * y, -1, p) % p)
        return x, y
    raise ArithmeticError("Unit has no norm representation modulo the chosen prime")


def crt_lift(value, modulus, new_residue, next_modulus):
    return value + modulus * ((new_residue - value) * pow(modulus, -1, next_modulus) % next_modulus)


def trial(bounded_offsets, z, h):
    offset = 9 ** h + 1
    remaining = set(bounded_offsets)
    conditions = []
    for p in inert_primes(7):
        if p > z or not remaining:
            break
        residue = greedy_residue(p, offset, remaining)
        if residue is None:
            continue
        covered = {s for s in remaining if (s - residue) % p == 0 and (s - residue) % (p*p)}
        remaining.difference_update(covered)
        conditions.append({"p": p, "residue": residue, "stage": "presieve", "covered": len(covered)})

    survivors = sorted(remaining)
    used = set()
    for s in survivors:
        for p in inert_primes(z + 1):
            if p not in used and (offset - s) % p:
                break
        used.add(p)
        conditions.append({"p": p, "residue": (s + p) % (p*p), "stage": "individual", "offset": s})

    x, y, modulus = 1, 2, 8
    for cond in conditions:
        p = cond["p"]
        u, v = local_pair(p, cond["residue"] - offset)
        x = crt_lift(x, modulus, u, p*p)
        y = crt_lift(y, modulus, v, p*p)
        modulus *= p*p
    return {"h": h, "large_offset": offset, "x": x, "y": y, "n": offset + x*x + y*y,
            "crt_modulus": modulus, "presieve_survivors": survivors, "conditions": conditions}


def generate(cutoff):
    if cutoff < 2:
        raise ValueError("The cutoff must be at least two")
    powers_9, powers_25 = list(powers(9, cutoff)), list(powers(25, cutoff))
    offsets = {a*i + b*j for i in powers_9 for j in powers_25
               for a,b in ((1,1), (4,1), (1,4)) if a*i + b*j <= cutoff}
    H = len(powers_9)
    z = 3 * H * len(powers_25)
    trials = [trial(offsets, z, h) for h in range(H, 2*H)]
    best = min(trials, key=lambda row: row["n"])
    return {"cutoff": cutoff, "primitive_offsets": len(offsets), "H": H, "K": z, **best,
            "trials": [{"h": row["h"], "survivors": len(row["presieve_survivors"]),
                        "n_digits": len(str(row["n"]))} for row in trials]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=int, nargs="?", default=10**6)
    print(json.dumps(generate(parser.parse_args().cutoff), indent=2))
