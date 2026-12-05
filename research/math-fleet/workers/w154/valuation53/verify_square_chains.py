"""Check the modular residues, all primality certificates and both ways to force an odd square."""
import json
from math import isqrt, prod
from pathlib import Path


def verify(certificate):
    if certificate["base"] != 53:
        raise ValueError("Expected base 53")
    certs = certificate["lucas"]
    passed = set()

    def prime(p):
        if p in passed:
            return
        if p < 100000:
            if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
                raise ValueError(f"Composite {p}")
        else:
            c = certs[str(p)]
            g = int(c["generator"])
            factors = [(int(q), e) for q, e in c["factors"]]
            if (not 1 < g < p or len({q for q, _ in factors}) != len(factors)
                    or not all(1 < q < p and isinstance(e, int) and e > 0 for q, e in factors)
                    or prod(q**e for q, e in factors) != p-1 or pow(g, p-1, p) != 1):
                raise ValueError(f"Invalid Lucas certificate for {p}")
            for q, _ in factors:
                prime(q)
                if pow(g, (p-1)//q, p) == 1:
                    raise ValueError(f"Order check failed for {p} at {q}")
        passed.add(p)

    expected = {12,13,14,15,16,17,19,20,21,22,23,29,32,34,36,38,40,43,45,49}
    rows = certificate["rows"]
    if len(rows) != len(expected) or {r["level"] for r in rows} != expected:
        raise ValueError("The valuation levels are incomplete")
    for row in rows:
        level, seed = row["level"], int(row["seed"])
        if pow(53, 1 << level, seed) != seed-1:
            raise ValueError(f"Invalid seed at level {level}")
        ends = []
        for path in row["paths"]:
            path = [int(p) for p in path]
            if not path or path[0] != seed:
                raise ValueError(f"Wrong initial vertex at level {level}")
            for i, p in enumerate(path):
                prime(p)
                if p in (2,53) or (i and (p >= path[i-1] or (path[i-1]+1) % p)):
                    raise ValueError(f"Invalid simple-prime edge at level {level}")
            ends.append(path[-1])
        r = int(row["square_prime"])
        prime(r)
        if len(ends) not in (1,2) or len(set(ends)) != len(ends) or r in (2,53):
            raise ValueError(f"Invalid square witness at level {level}")
        if len(ends) == 1:
            valid = (ends[0]+1) % (r*r) == 0
        else:
            valid = all((p+1) % r == 0 for p in ends)
        if not valid:
            raise ValueError(f"Square does not follow at level {level}")
    return len(rows)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("square-chains.json").read_bytes())
    print(f"Verified {verify(data)} exact repeated-53 exclusions.")
