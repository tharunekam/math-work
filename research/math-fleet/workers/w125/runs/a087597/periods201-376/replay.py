"""Verify the ECPP/Lucas proofs and every endpoint at widths 201 through 376."""
import importlib.util
import json
from math import prod
from pathlib import Path


def read(path):
    return json.loads(path.read_text())


def main():
    here = Path(__file__).resolve().parent
    reference = here.parent / "periods101-200" / "replay.py"
    spec = importlib.util.spec_from_file_location("endpoint_verifier", reference)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)

    small = verifier.check_small(read(here / "lucas.json"))
    large = set()
    for path in sorted(here.glob("ecpp-*.json")):
        for name, certificate in read(path).items():
            p = int(name)
            assert p not in small and p not in large
            verifier.check_elliptic(p, certificate, small)
            large.add(p)

    factors = read(here / "factors.json")
    assert set(map(int, factors)) == set(range(201, 377))
    proved = small | large
    rows = []
    for n in range(201, 377):
        row = {int(p): e for p, e in factors[str(n)].items()}
        assert row.keys() <= proved and all(type(e) is int and e > 0 for e in row.values())
        assert prod(p**e for p, e in row.items()) == 10**n - 1
        rows.append(verifier.endpoints(n, row))

    result = dict(small_primes_verified=len(small), elliptic_prime_proofs=len(large),
                  widths=len(rows), first=rows[0]["width"], last=rows[-1]["width"],
                  candidate_rows=sum(r["tested"] for r in rows),
                  max_v=max(r["v"] for r in rows),
                  nonconstant_survivors=sum(len(r["nonconstant"]) for r in rows),
                  rows=rows)
    print(json.dumps(result, indent=2, sort_keys=True))
    assert result["nonconstant_survivors"] == 0


if __name__ == "__main__":
    main()
