"""Verify the H15 pair types with storage linear in p plus the exceptional pair count."""
import argparse
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import isqrt
from pathlib import Path


def split(marks, p, g, multiplier, shift):
    """Construct the affine decoder and keep one natural mark per field coordinate."""
    modulus = p * (p - 1)
    if len(set(marks)) != len(marks) or any(type(x) is not int or x < 0 for x in marks):
        raise ValueError("expected distinct natural marks")
    if p < 3 or p % 2 == 0 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("expected an odd prime")
    inverse = pow(multiplier, -1, modulus)
    powers = [1]
    for _ in range(p - 1):
        powers.append(powers[-1] * g % p)
    if len(set(powers[:-1])) != p - 1 or powers[-1] != 1:
        raise ValueError("expected a primitive root")
    roots = [p] * p
    for z in range((p + 1) // 2):
        roots[z * z % p] = z
    lift = [0] * p
    regular, exceptional = [], []
    for x in sorted(marks):
        decoded = (x + shift) * inverse
        label = decoded % p
        if label == powers[decoded % (p - 1)] and not lift[label]:
            lift[label] = x + 1
            regular.append(x)
        else:
            exceptional.append(x)
    return inverse, powers, roots, lift, regular, exceptional


def verify(marks, p, g, multiplier, shift):
    inverse, powers, roots, lift, regular, exceptional = split(marks, p, g, multiplier, shift)
    counts = dict.fromkeys(("EE/EE", "ER/ER", "EE/ER", "ER/RR", "EE/RR"), 0)
    exceptional_pairs = {}
    for a, b in combinations_with_replacement(exceptional, 2):
        total = a + b
        if total in exceptional_pairs:
            return False, ("EE/EE", exceptional_pairs[total], (a, b))
        exceptional_pairs[total] = (a, b)
        counts["EE/EE"] += 1

    reciprocals = [0] + [pow(z, -1, p) for z in range(1, p)]
    for e, f in combinations(exceptional, 2):
        gap = f - e
        decoded = gap * inverse
        ratio = powers[decoded % (p - 1)]
        if ratio != 1:
            small_label = decoded * reciprocals[(ratio - 1) % p] % p
            large_label = (small_label + decoded) % p
            a, b = lift[large_label], lift[small_label]
            if a and b and a == b + gap:
                return False, ("ER/ER", (e, a - 1), (f, b - 1))
        counts["ER/ER"] += 1

    for total, old_pair in exceptional_pairs.items():
        for e in exceptional:
            counts["EE/ER"] += 1
            candidate = total - e
            if candidate >= 0 and lift[(candidate + shift) * inverse % p] == candidate + 1:
                return False, ("EE/ER", old_pair, (e, candidate))

    half = (p + 1) // 2

    def regular_sum(total):
        decoded = (total + 2 * shift) * inverse
        midpoint = decoded * half % p
        product = powers[decoded % (p - 1)]
        radius = roots[(midpoint * midpoint - product) % p]
        if radius < p:
            a, b = lift[(midpoint + radius) % p], lift[(midpoint - radius) % p]
            if a and b and a + b == total + 2:
                return a - 1, b - 1
        return None

    for total, old_pair in exceptional_pairs.items():
        pair = regular_sum(total)
        if pair is not None:
            return False, ("EE/RR", old_pair, pair)
        counts["EE/RR"] += 1
    for e in exceptional:
        for x in regular:
            pair = regular_sum(e + x)
            if pair is not None:
                return False, ("ER/RR", (e, x), pair)
            counts["ER/RR"] += 1
    return True, {"regular": len(regular), "exceptional": len(exceptional), "checks": counts}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("witness", type=Path)
    cli.add_argument("parameters", nargs=4, type=int, metavar="INTEGER", help="prime, generator, multiplier and rotation")
    args = cli.parse_args()
    source = args.witness.read_bytes()
    passed, result = verify(json.loads(source)["marks"], *args.parameters)
    receipt = {
        "passed": passed, "witness_sha256": sha256(source).hexdigest(), "result": result,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(receipt, sort_keys=True, indent=2))
    if not passed:
        raise SystemExit(1)
