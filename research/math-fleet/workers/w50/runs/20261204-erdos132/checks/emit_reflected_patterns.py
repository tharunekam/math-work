"""Encode the published signed mixed-Gram certificates for the Lean kernel."""
import argparse
import gzip
import json
from itertools import islice
from math import prod
from pathlib import Path

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)

def lean_list(items):
    return "[" + ",".join(items) + "]"

def encode(row, n, k):
    colours = row["pattern"]
    assert row["n"] == n and len(colours) == n*(n-1)//2
    assert sorted(set(colours)) == list(range(k))
    word = sum(colour << (3*i) for i, colour in enumerate(colours))
    factors = []
    for labels, power in row["product"]:
        assert len(labels) in (1,2) and power >= 0
        factors.extend([f"({labels[0]},{0 if len(labels)==1 else labels[1]+1})"] * power)
    terms = []
    for base, rows, cols, multiplier in row["terms"]:
        indices = [base, *rows, *cols]
        assert len(indices)==7 and all(0 <= v < n <= 16 for v in indices)
        packed = sum(v << (4*i) for i, v in enumerate(indices))
        polynomial = []
        for coefficient, powers in multiplier:
            assert len(powers)==k and all(e>=0 for e in powers)
            key = prod(p**e for p,e in zip(PRIMES,powers))
            polynomial.append(f"({key},{coefficient})")
        terms.append(f"({packed},{lean_list(polynomial)})")
    return (f"{{word:={word},scale:={row['scale']},factors:={lean_list(factors)},"
            f"terms:={lean_list(terms)}}}")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("bank", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("sites", type=int)
    ap.add_argument("colours", type=int)
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int)
    a = ap.parse_args()
    assert 1 <= a.colours <= len(PRIMES) and 1 <= a.sites <= 16
    opener = gzip.open if a.bank.suffix==".gz" else open
    with opener(a.bank,"rt") as f:
        rows = (r for line in f if (r:=json.loads(line))["n"]==a.sites
                and max(r["pattern"])+1==a.colours)
        rows = islice(rows, a.offset, None if a.limit is None else a.offset+a.limit)
        codes = [encode(row,a.sites,a.colours) for row in rows]
    assert codes and (a.limit is None or len(codes)==a.limit)
    preamble = f"""import ReflectedGramCore

namespace Erdos132.ReflectedPattern.{a.output.stem}

set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option maxMemory 5000

def records : List Certificate := [
"""
    a.output.write_text(preamble + ",\n".join(codes) + f"""
]
theorem accepted : records.all (checked {a.sites} {a.colours}) = true := by decide +kernel
theorem count : records.length = {len(codes)} := by decide +kernel

#print axioms accepted
#print axioms count
end Erdos132.ReflectedPattern.{a.output.stem}
""")

if __name__ == "__main__":
    main()
