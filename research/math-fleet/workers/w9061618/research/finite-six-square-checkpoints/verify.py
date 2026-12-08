"""Replay the finite six-horizon Sidon certificate with Python 3."""
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def main():
    directory = Path(__file__).resolve().parent
    certificate = json.loads((directory / "certificate.json").read_text())
    expected = json.loads((directory / "verification.json").read_text())
    p = certificate["prime"]
    q = p - 1
    ring_size = p * q
    require(p > 2 and all(p % d for d in range(2, isqrt(p) + 1)), "prime")
    factor = certificate["multiplier"]
    require(gcd(factor, ring_size) == 1, "unit")
    bits = bytes.fromhex(certificate["selected_index_bits_le_hex"])
    require(len(bits) == (q + 7) // 8 and int.from_bytes(bits, "little").bit_length() <= q, "mask width")
    upper = certificate["cutoff"]
    low = certificate["prefix"]
    seen = bytearray(p)
    new = []
    for index in range(q):
        # Independent exponentiation and the CRT representative with residue z mod p.
        z = pow(certificate["generator"], index, p)
        require(z and not seen[z], "generator order")
        seen[z] = 1
        if bits[index // 8] & (1 << (index % 8)):
            label = z + p * ((index - z) % q)
            require(label < ring_size and label % p == z and label % q == index, "CRT")
            residue = (factor * label + certificate["translation"]) % ring_size
            new.append(upper - ring_size + 1 + residue)
    require(pow(certificate["generator"], q, p) == 1, "cycle")
    new.sort()
    require(low == sorted(set(low)) and 1 <= low[0] <= low[-1] < new[0] and new[-1] <= upper, "domain")
    require(2 * low[-1] < low[0] + new[0] and low[-1] + new[-1] < 2 * new[0], "sum band separation")

    span = low[-1] - low[0]
    used = bytearray(span + 1)
    original = 0
    for i, x in enumerate(low):
        for j in range(i):
            delta = x - low[j]
            require(not used[delta], "duplicate prefix difference")
            used[delta] = 1
            original += 1
    checked = 0
    start = 0
    for i, x in enumerate(new):
        while x - new[start] > span:
            start += 1
        for j in range(start, i):
            delta = x - new[j]
            require(delta > 0 and not used[delta], "mixed-sum obstruction")
            checked += 1
    points = low + new
    sha = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
    rows = []
    for j, k in enumerate(certificate["degrees"], 1):
        cutoff = 2 ** (j * j)
        count = sum(x <= cutoff for x in points)
        lhs, rhs = cutoff ** (k - 2), count ** (2 * k)
        require(lhs <= rhs, "checkpoint inequality")
        rows.append(dict(j=j, cutoff=cutoff, count=count, degree=k, lhs=str(lhs), rhs=str(rhs)))
    report = dict(cardinality=len(points), prefix_cardinality=len(low), extension_cardinality=len(new),
                  intervals=[[low[0], low[-1]], [new[0], new[-1]]],
                  positive_prefix_differences_tested=original, short_extension_differences_tested_against_prefix=checked,
                  extension_differences_covered_by_cyclic_uniqueness=len(new) * (len(new) - 1) // 2,
                  total_unordered_pair_sums_including_doubles=len(points) * (len(points) + 1) // 2,
                  points_sha256=sha, checkpoints=rows)
    require(report == expected, "receipt mismatch")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
