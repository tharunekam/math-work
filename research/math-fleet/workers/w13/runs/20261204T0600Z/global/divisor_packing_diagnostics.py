#!/usr/bin/env python3
"""Extract and independently verify sparse large-divisor packing certificates."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path


def divisors(factorization):
    values = [1]
    for prime, exponent in factorization:
        values = [d * prime**e for d in values for e in range(exponent + 1)]
    return sorted(values)


def main():
    directory = Path(__file__).parent
    source = directory / "mass_diagnostics.json"
    data = json.loads(source.read_text())
    results = []
    for endpoint in data["results"]:
        n = endpoint["n"]
        divisor_rows = [divisors(row["factorization"]) for row in endpoint["rows"]]
        certificates = []
        for K in range(1, min(128, endpoint["window"]) + 1):
            D = sorted({d for row in divisor_rows[:K] for d in row
                        if K < d and d*d < n-K})
            margin = 4 * len(D) - K * (K+5)
            if margin <= 0:
                continue
            B = max(D)
            assert B*B < n-K
            assert len(set(D)) == len(D)
            # This verification uses only ordinary integer arithmetic and
            # does not rely on primality or factorization of any predecessor.
            assert all(K < d <= B and 0 < n % d <= K for d in D)
            certificates.append({"K": K, "B": B, "D_count": len(D),
                                 "four_D_count_minus_budget": margin, "D": D})
        first = certificates[0] if certificates else None
        strongest = max(certificates, key=lambda c:c["four_D_count_minus_budget"]) if certificates else None
        result = {"n": n, "first_certificate": first, "strongest_certificate": strongest,
                  "searched_window_lengths": [1, min(128, endpoint["window"])]}
        results.append(result)
        print(json.dumps({"n": n, "first_K": first and first["K"],
                          "strongest_K": strongest and strongest["K"],
                          "strongest_D_count": strongest and strongest["D_count"],
                          "strongest_margin": strongest and strongest["four_D_count_minus_budget"]}), flush=True)
    record = {"created_at":datetime.now(timezone.utc).isoformat(),
              "scope":"Sufficient certificates at a sparse list of endpoints only; no interval or root proof.",
              "mathematical_criterion":"K<n, B*B<n-K, distinct d in D satisfy K<d<=B and1<=n%d<=K; if4*card(D)>K*(K+5), divisor mass exceeds its budget.",
              "input_sha256":sha256(source.read_bytes()).hexdigest(),
              "script_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "results":results}
    target = directory/"divisor_packing_diagnostics.json"
    target.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({"saved":str(target),"certified_endpoint_count":sum(r["first_certificate"] is not None for r in results)}))


if __name__ == '__main__':
    main()
