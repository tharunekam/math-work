"""Independently replay a supplier exclusion by modular progressions and bounded discrete logs."""

import argparse
from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt, prod
import json
from pathlib import Path


def can_be_binary_root(p, bound):
    # a=4j+2. This checks all admissible j using baby steps and giant steps.
    if p % 4 != 1 or bound < 2:
        return False
    maximum = (bound - 2) // 4
    width = isqrt(maximum) + 1
    residues = {}
    power = 1
    for j in range(width):
        residues.setdefault(power, j)
        power = 16*power % p
    target = -pow(4, -1, p) % p
    stride = pow(power, -1, p)
    for block in range(maximum//width + 1):
        digit = residues.get(target)
        if digit is not None and block*width+digit <= maximum:
            return True
        target = target * stride % p
    return False


def verify(pair_file, certificate):
    raw = pair_file.read_bytes()
    proof = json.loads(certificate.read_bytes())
    if sha256(raw).hexdigest() != proof["input_sha256"]:
        raise ValueError("Input digest mismatch")
    lines = raw.decode("ascii").splitlines()
    summary = json.loads(lines.pop())
    assert summary["bits"] == 2048 and summary["full_capacity"] < 524288
    rows = [tuple(map(int, row.split())) for row in lines]
    M = 1 << proof["bits"]
    powers = [53**j for j in range(359)]
    X = proof["envelope_binary_exponent_bound"]
    assert X == sum(2047-((2**u*53**v-2).bit_length()-1)+u for u,v in rows)
    trial = prod(k for k in range(2, 500) if all(k%d for d in range(2, isqrt(k)+1)))
    k53 = bisect_right(powers, M)-1
    independent = []
    for u,v in rows:
        terminal = 2**u*53**v-1
        if terminal+1 > M or (terminal != 3 and pow(3,terminal-1,terminal) != 1):
            continue
        independent.append((u,v,terminal))
    assert len(independent) == proof["base_3_survivors"]

    @lru_cache(maxsize=None)
    def reaches_root(prime):
        if (pow(53, 262144, prime) == prime-1 or can_be_binary_root(prime, X)):
            return True
        # All these primes are 1 mod 3. Possible parents are also 1 mod 3,
        # so k is even and k=2 mod 3, equivalently k=2 mod 6.
        assert prime % 3 == 1 and prime > 500
        for k in range(2, M//prime+1, 6):
            parent = k*prime-1
            if parent % 5 == 4 or gcd(parent, trial) != 1:
                continue
            if pow(2, parent-1, parent) != 1 or pow(3, parent-1, parent) != 1:
                continue
            if reaches_root(parent):
                return True
        return False

    def height(z):
        # floor(log_53 z), calculated by successive exact divisions.
        exponent = 0
        while z >= 53:
            exponent += 1
            z //= 53
        return exponent

    excluded = {(row["u"],row["v"]):row["charge"] for row in proof["unreachable"]}
    if len(excluded) != len(proof["unreachable"]):
        raise ValueError("Duplicate exclusion")
    checked = set()
    bound = 0
    before = 0
    simple = 0
    for u,v,t in independent:
        simple += k53-height(2**u)
        if t == 3:
            continue
        cost = v + height((M-2)//(2*(t-1)))
        before += cost
        if (u,v) in excluded:
            assert t > (M >> proof["radius"]) and not reaches_root(t)
            assert cost == excluded[u,v]
            checked.add((u,v))
        else:
            bound += cost
    assert checked == set(excluded)
    assert (simple,before,bound) == (proof["ordinary_capacity"],proof["path_capacity"],
                                     proof["remaining_capacity"])
    assert (bound < 262144) == proof["excludes_early_branch"]
    return {"certificate_sha256":sha256(certificate.read_bytes()).hexdigest(),
            "checked_terminal_exclusions":len(checked),"bound":bound,
            "largest_prime_bits_excluded":proof["bits"],"supplier_nodes":reaches_root.cache_info().misses}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.pairs,args.certificate),indent=2))
