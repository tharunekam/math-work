"""Generate explicit finite witnesses; Lean must separately certify all rows."""

import json
from pathlib import Path


def generate(out: Path) -> None:
    bound = 100_000
    prime = [True] * (bound + 1)
    prime[0] = prime[1] = False
    for i in range(2, int(bound**0.5) + 1):
        if prime[i]:
            prime[i * i : bound + 1 : i] = [False] * ((bound - i * i) // i + 1)
    primes = [i for i, value in enumerate(prime) if value]
    offsets = []
    for k in range(1, 501):
        r = primes[k - 1]
        q = pow(k, -1, r)
        if prime[q]:
            offsets.append((k, r, q))
    witnesses = []
    for n in range(4, 3001):
        witness = next(((n - k, k, r, q) for k, r, q in offsets if k < n and prime[n - k]), None)
        if witness is None:
            raise RuntimeError(f"No certificate for {n}")
        p, k, r, q = witness
        witnesses.append(dict(n=n, p=p, k=k, nth_prime=r, inverse=q))
    used = {row["k"] for row in witnesses}
    facts = [dict(k=k, nth_prime=r, inverse=q) for k, r, q in offsets if k in used]
    out.mkdir(parents=True, exist_ok=True)
    (out / "witnesses.json").write_text(json.dumps(witnesses, indent=2) + "\n")
    (out / "offset-facts.json").write_text(json.dumps(facts, indent=2) + "\n")
    table = {"columns": ["n", "p", "k", "nth_prime", "inverse"],
             "rows": [[row[key] for key in ("n", "p", "k", "nth_prime", "inverse")] for row in witnesses],
             "scope": "Every integer 4 <= n <= 3000", "status": "data; not a Lean verdict"}
    (out / "witness-table.json").write_text(json.dumps(table, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    generate(Path(__file__).resolve().parent)
