"""Independently replay the two-repeated-prime Lean instances and integer certificates."""
import json
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
Q = 970157363036161
LEVELS = [1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(data, source):
    require(data["base"] == Q and data["level_at_53"] == 23, "Wrong base or level")
    certs = data["lucas"]

    @cache
    def prime(p):
        if p < 30000:
            return p >= 2 and all(p % s for s in range(2, isqrt(p)+1))
        proof = certs[str(p)]
        g, fs = proof["g"], proof["factors"]
        return (1 < g < p and all(2 <= s < p and e > 0 and prime(s) for s, e in fs)
                and prod(s**e for s, e in fs) == p-1 and pow(g,p-1,p) == 1
                and all(gcd(pow(g,(p-1)//s,p)-1,p) == 1 for s, _ in fs))

    def terms(block):
        return [int(x) for x in re.findall(r"\d+", block)]

    pattern = r"have forced : (\d+) ∣ n := by.*?dvd_pow_add_one_of_powMod (\d+) \(2\^(\d+)\) (\d+) (\d+)\s+\(by norm_num\) \(by norm_num\) \(by decide \+kernel\)\s+exact UnitaryOrdinaryPaths\.(square|collision) h ordinary \(p := (\d+)\)(?: \(s := (\d+)\))? \(r := (\d+)\)\s+(\[[^\]]*\])(?: (\[[^\]]*\]))?"
    parsed = re.findall(pattern,source,re.S)
    require(len(parsed) == len(data["rows"]) == len(LEVELS), "Unexpected Lean case count")
    require([r["j"] for r in data["rows"]] == LEVELS, "Wrong exponent levels")
    for row, groups in zip(data["rows"], parsed, strict=True):
        j, q, r, paths = row["j"], row["seed"], row["terminal"], row["paths"]
        forced, base, exp, numerator, fuel, kind, p, s, sink, left, right = groups
        require(int(forced) == int(numerator) == q and int(base) == Q and int(exp) == j
                and 2**j < 16**int(fuel), "Lean modular evidence mismatch")
        require(pow(Q, 2**j, q) == q-1, "Bad origin congruence")
        require(int(sink) == r and int(p) == paths[0][-1] and [q]+terms(left) == paths[0],
                "Lean square or first path mismatch")
        require(all(prime(p) and p not in (2,53,Q) for path in paths for p in path+[r]),
                "Uncertified ordinary prime")
        require(all(path[0] == q and all((p+1)%s == 0 for p,s in zip(path,path[1:]))
                    for path in paths), "Broken divisibility")
        if kind == "square":
            require(len(paths) == 1 and not right and (int(p)+1)%r**2 == 0, "Invalid square")
        else:
            require(len(paths) == 2 and [q]+terms(right) == paths[1] and int(s) == paths[1][-1]
                    and int(p) != int(s) and all((v[-1]+1)%r == 0 for v in paths),
                    "Invalid two-supplier certificate")
    require("128 ∣ n.factorization "+str(Q) in source, "Missing final declaration")
    # Exhausting residues modulo 128 suffices for the last implication.
    left = [f for f in range(0,128,2) if all(f % 2**(j+1) != 2**j for j in range(1,7))]
    require(left == [0], "Wrong final bound")
    return {"base":Q, "level_at_53":23, "secondary_dyadic_exclusions":LEVELS,
            "residual_even_classes_modulo_128":left, "checked_lean_case_blocks":len(parsed),
            "large_lucas_nodes":len(certs), "largest_prime_checked":max(int(s) for s in certs)}


if __name__ == "__main__":
    print(json.dumps(verify(json.loads((HERE/"second-exponent-paths.json").read_text()),
                            (HERE/"Unitary53SecondExponent.lean").read_text()),indent=2))
