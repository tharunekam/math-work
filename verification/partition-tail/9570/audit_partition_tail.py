"""Cross-check exported witnesses and produce a deterministic full-range receipt.

Run beside both TSV files, their receipts, and verify_partition_tail.py.
The independent divisor-sum recurrence follows by logarithmically
differentiating the ordinary and distinct partition generating products.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def divisor_counts(limit):
    sigma = [0] * (limit+1)
    for divisor in range(1, limit+1):
        for n in range(divisor, limit+1, divisor):
            sigma[n] += divisor
    # For Q(x)=P(x)/P(x²), xQ'/Q has coefficient σ(n)-2σ(n/2).
    alt = [s - (2*sigma[j//2] if j%2 == 0 else 0) for j, s in enumerate(sigma)]
    ordinary, distinct = [1], [1]
    for n in range(1, limit+1):
        p, rp = divmod(sum(ordinary[n-i]*sigma[i] for i in range(1,n+1)), n)
        q, rq = divmod(sum(distinct[n-i]*alt[i] for i in range(1,n+1)), n)
        if rp or rq:
            raise ArithmeticError(f"nonintegral partition coefficient at n={n}")
        ordinary.append(p)
        distinct.append(q)
    return ordinary, distinct


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="+", type=Path, help="Generation receipts in increasing order")
    parser.add_argument("--out", type=Path, default=Path("partition-prime-audit.json"))
    args = parser.parse_args()
    parts = [(r, json.loads(r.read_text())) for r in args.receipts]
    first = parts[0][1]["first"]
    last = parts[-1][1]["last"]
    p, q = divisor_counts(last)
    want = first
    maxima = []
    maximum = 0
    counts = {}
    by_range = []
    lengths = []
    canonical = hashlib.sha256()
    for path, meta in parts:
        data = path.with_name(meta["data"])
        if not (sha(data) == meta["data_sha256"] and sha(Path(__file__).with_name("verify_partition_tail.py")) == meta["source_sha256"]):
            raise ValueError(f"source or data digest mismatch for {path}")
        if want != meta["first"]:
            raise ValueError("noncontiguous range")
        with data.open(encoding="ascii", newline="") as fp:
            reader = csv.DictReader(fp, delimiter="\t")
            if reader.fieldnames != ["n", "p", "q", "k", "prime"]:
                raise ValueError("unexpected TSV fields")
            for row in reader:
                n, pn, qn, k, N = [int(row[key]) for key in reader.fieldnames]
                if not (n == want and p[n] == pn and q[n] == qn and 1 <= k <= n and N == k*pn*qn*(pn-qn)-1):
                    raise ValueError(f"row mismatch at {want}")
                canonical.update(("\t".join(str(x) for x in [n,pn,qn,k,N]) + "\n").encode("ascii"))
                want += 1
                counts[k] = counts.get(k, 0) + 1
                lengths.append(len(str(N)))
                if k > maximum:
                    maximum, maxima = k, [n]
                elif k == maximum:
                    maxima.append(n)
        if want != meta["last"]+1:
            raise ValueError(f"wrong last row in {data}")
        by_range.append({"first": meta["first"], "last": meta["last"], "rows": meta["total_rows"], "table": data.name, "table_sha256": sha(data), "generation_receipt": path.name, "generation_receipt_sha256": sha(path)})
    result = {
        "claim": "aa2cb14d4be3b99b92f57d774d350b569966e128",
        "registered_target": "OMA.R_oeis_a239207_R1.H2",
        "first": first, "last": last, "count": want-first,
        "least_k_maximum": maximum, "least_k_maximizers": maxima,
        "least_k_equals_one": counts.get(1, 0),
        "prime_decimal_digits_min": min(lengths), "prime_decimal_digits_max": max(lengths),
        "sha256_all_data_rows_without_headers": canonical.hexdigest(), "files": by_range,
        "generation_source_sha256": parts[0][1]["source_sha256"],
        "audit_source_sha256": sha(Path(__file__)),
        "independent_readback": "Validated every decimal entry via sigma and signed-sigma recurrences for the partition coefficients, every k bound, and exact reconstruction of its prime. Primality is proved by fmpz_is_prime in the listed source-bound generation receipts.",
        "primality_provenance": {
            "python_flint": "0.9.0", "flint": "3.6.0",
            "binding": "https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/fmpz.pyx",
            "binding_git_blob": "2d6e3cf10d283e9e410d6b4970b5087302effa67",
            "implementation": "https://github.com/flintlib/flint/blob/v3.6.0/src/fmpz/is_prime.c",
            "implementation_git_blob": "9253a244d5bcc3d21c0991e9c5b5d272e3d88e53",
            "algorithm": "The Python method calls fmpz_is_prime. FLINT 3.6.0 selects _fmpz_is_prime(n, 1), with classical primality-proving tests and an APRCL fallback.",
        },
        "replay": [m["replay"] for _,m in parts] + ["python audit_partition_tail.py " + " ".join(r.name for r,_ in parts) + " --out " + args.out.name],
    }
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
