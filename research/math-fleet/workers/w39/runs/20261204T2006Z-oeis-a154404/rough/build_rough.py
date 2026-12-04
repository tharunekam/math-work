"""Translate public integer weights and index witnesses to finite Lean certificates."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


THRESHOLD = 49_807_516_614_308
LIMIT = 73
MODULUS = 30
PRIMES = tuple(p for p in range(2, LIMIT+1) if all(p % d for d in range(2, isqrt(p)+1)))


def generate(coefficients, indices, out):
    classes = json.loads(coefficients.read_text())
    triples = json.loads(indices.read_text())
    pairs = {x:(s,t) for x,s,t in triples}
    if len(pairs) != len(triples):
        raise ValueError("repeated shift in source index")
    if sorted(c["residue"] for c in classes) != list(range(MODULUS)):
        raise ValueError("missing or repeated base class")
    out.mkdir(parents=True, exist_ok=True)
    generated = {}
    names = []
    for c in sorted(classes,key=lambda row:row["residue"]):
        r = c["residue"]
        if c["modulus"] != MODULUS or c["prime_limit"] != LIMIT:
            raise ValueError("unexpected wheel")
        rows = c["weights"]
        cap = max(w for x,w in rows)
        limits = [0]*(LIMIT+1)
        for p in PRIMES:
            buckets = Counter()
            for x,w in rows:
                buckets[x%p] += w
            limits[p] = buckets[r%p] if MODULUS%p==0 else max(buckets.values())
        if sum(w for x,w in rows) <= sum(limits)+2*cap:
            raise ValueError("invalid claimed three-survivor margin")
        name = f"RoughClass{r:02d}"
        names.append(name)
        leanrows = [f"  ⟨{x}, {w}, {pairs[x][0]}, {pairs[x][1]}⟩" for x,w in rows]
        lines = ["import RoughFamily", "", f"namespace HouZengRough.{name}", "",
                 "set_option maxRecDepth 32768", "set_option maxHeartbeats 4000000", "",
                 "private def rows : List Row := [", ",\n".join(leanrows)+"]", "",
                 f"private def bounds : List ℕ := {limits}", "",
                 "private theorem distinct_shifts : (rows.map Row.shift).Nodup := by decide",
                 f"private theorem valid_rows : rows.all (rowOK {THRESHOLD} {cap}) = true := by decide", ""]
        # Each prime's closed kernel reduction has an independent resource budget.
        for p in PRIMES:
            lines.append(f"private theorem valid_bucket_{p} : bucketOK rows bounds {r} {p} = true := by decide")
        lines.extend(["", f"private theorem valid_buckets : smallPrimes.all (bucketOK rows bounds {r}) = true := by",
                      f"  have he : smallPrimes = ({list(PRIMES)} : List ℕ) := by decide",
                      "  rw [he]", "  simp [List.all, " + ", ".join(f"valid_bucket_{p}" for p in PRIMES) + "]"])
        lines.extend(["", "theorem bound {n : ℕ} " + f"(hn : {THRESHOLD} ≤ n) (hr : n % 30 = {r}) : HasThree n :=",
                      f"  family_sound {THRESHOLD} {r} {cap} rows bounds distinct_shifts valid_rows valid_buckets",
                      "    (by decide) hn hr", "", f"end HouZengRough.{name}", ""])
        generated[name + ".lean"] = "\n".join(lines)
    lines = [*("import "+name for name in names),"","namespace HouZengRough","",
             f"theorem three_rough_residuals (n : ℕ) (hn : {THRESHOLD} ≤ n) : HasThree n := by",
             "  obtain ⟨r, hr, he⟩ : ∃ r : ℕ, r < 30 ∧ n % 30 = r := ⟨_, Nat.mod_lt _ (by decide), rfl⟩",
             "  interval_cases r"]
    lines.extend(f"  · exact {name}.bound hn he" for name in names)
    lines.extend(["","end HouZengRough",""])
    generated["Rough73.lean"] = "\n".join(lines)
    for name,source in generated.items():
        (out/name).write_text(source)
    return {name: sha256(source.encode()).hexdigest() for name,source in generated.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", type=Path)
    parser.add_argument("indices", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(generate(args.coefficients,args.indices,args.output),indent=2))
