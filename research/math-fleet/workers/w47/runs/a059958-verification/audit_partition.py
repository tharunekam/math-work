"""Replay the A059958 certificate topology and independently test each discriminant."""
import argparse
from collections import Counter
import hashlib
import json
from math import isqrt
from pathlib import Path
import re


SOURCE_SHA = "e54dc40e01772e1edfdbfa436e1c752852a2f81d8b980706009fcc0801a9a27d"
TARGET = "OMA.R_oeis_a059958_R1_H2_R1.H2"
WITNESS = 567969628457303709
LIMIT = WITNESS * (WITNESS + 1)
NODE = re.compile(r"theorem c(\d+) : A059958ModularSearch\.holds (\d+) (\d+) (\d+) := (.+)")
JOIN = re.compile(r"A059958ModularSearch\.branches (\d+) (\d+) (\d+) (\d+) rfl c(\d+) c(\d+)")


def audit(source):
    raw = source.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SOURCE_SHA
    text = raw.decode("utf-8")
    assert f"theorem OMA.solution : {TARGET} :=" in text
    primes = [n for n in range(2, 1202) if all(n % d for d in range(2, isqrt(n) + 1))]
    assert len(primes) == 197
    assert list(map(int, re.search(r"def allowed : List Nat := \[([^\]]+)\]", text)[1].split(", "))) == primes
    residues = re.search(r"def checks : List \(Nat × Nat\) := \[(.*?)\]", text, re.S)[1]
    masks = [(int(m), int(bits)) for m, bits in re.findall(r"\((\d+), (\d+)\)", residues)]
    assert len(masks) == 23
    for modulus, bits in masks:
        assert bits == sum(1 << r for r in {x*x % modulus for x in range(modulus)})

    states = []
    joins = {}
    for line in text.splitlines():
        if not line.startswith("theorem c") or not re.match(r"theorem c\d", line):
            continue
        match = NODE.fullmatch(line)
        assert match, line
        ordinal, index, count, product = map(int, match.groups()[:4])
        assert ordinal == len(states)
        states.append((index, count, product))
        if match[5] == "by decide +kernel":
            continue
        parts = JOIN.fullmatch(match[5])
        assert parts, line
        j, k, value, prime, yes, no = map(int, parts.groups())
        assert (j, k+1, value) == states[ordinal]
        assert primes[j] == prime and yes < ordinal and no < ordinal
        assert states[yes] == (j+1, k, value*prime)
        assert states[no] == (j+1, k+1, value)
        joins[ordinal] = (yes, no)

    root = len(states) - 1
    assert states[root] == (0, 24, 1)
    assert f"A059958ModularSearch.sound _ _ _ _ c{root}" in text
    stack, seen, leaves = [root], set(), []
    while stack:
        node = stack.pop()
        assert node not in seen
        seen.add(node)
        if node in joins:
            stack.extend(joins[node])
        else:
            leaves.append(node)
    assert len(seen) == len(states)

    # Enumerate combinations using increasing indices. Suffix products provide
    # the smallest possible completion, independently of Lean's recursion.
    prefix = [1]
    for p in primes:
        prefix.append(prefix[-1] * p)
    screened, multipliers, leaf_load = Counter(), Counter(), Counter()
    supports = 0
    count = 0
    maximum = 0
    def enumerate_suffix(i, k, acc):
        nonlocal supports, count, maximum
        if k == 0:
            if acc > LIMIT:
                return
            supports += 1
            for t in range(1, LIMIT // acc + 1):
                value = 4 * t * acc + 1
                assert isqrt(value)**2 != value, (acc, t, value)
                modulus = next((m for m, bits in masks if not (bits >> (value % m)) & 1), None)
                assert modulus is not None, (acc, t, value)
                screened[modulus] += 1
                multipliers[t] += 1
                maximum = max(maximum, t)
                count += 1
            return
        for j in range(i, len(primes) - k + 1):
            if acc * (prefix[j+k] // prefix[j]) > LIMIT:
                break
            enumerate_suffix(j+1, k-1, acc*primes[j])

    for leaf in leaves:
        before = count
        enumerate_suffix(*states[leaf])
        leaf_load[count-before] += 1
    assert supports == 1185561 and count == 1310494 and maximum == 13
    assert len(states) == 3407 and len(leaves) == 1704 and len(joins) == 1703
    return {
        "proof_sha256": SOURCE_SHA, "target": TARGET, "cap": str(LIMIT),
        "prime_count": len(primes), "nodes": len(states), "terminal_nodes": len(leaves),
        "binary_join_nodes": len(joins), "prime_supports": supports, "multiples": count,
        "perfect_square_discriminants": 0, "maximum_multiplier": maximum,
        "max_terminal_multiples": max(leaf_load), "empty_terminal_nodes": leaf_load[0],
        "multipliers": sorted(multipliers.items()), "first_modular_rejections": sorted(screened.items()),
        "checks": ["literal prime list", "23 exact sets of quadratic residues", "every branch edge",
                   "unique reachability from (0,24,1)", "all multiples through the cap",
                   "integer square root and independent modular test on every discriminant"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    arguments = parser.parse_args()
    print(json.dumps(audit(arguments.proof), indent=2))
