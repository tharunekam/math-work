"""Verify trial primality and all successor factorizations in the original catalogue.

Usage: python3 realization.py native-inputs.zip [--write witness.json | --check witness.json]
Only the Python standard library is required.
"""
import argparse
from collections import Counter
import hashlib
from itertools import takewhile
import json
from math import isqrt, prod
from pathlib import Path
import re
from zipfile import ZipFile

ARCHIVE_SHA256 = "d898d165d214861eb6afb7db531503e06dd90057608f980a1f66e94a77d82da6"
INPUTS = "Support53791CatalogueInputs.lean"
COVER = "Support53791CatalogueCoverage.lean"


def natural_list(contents):
    if not re.fullmatch(r"\s*\d+(?:\s*,\s*\d+)*\s*", contents):
        raise ValueError("Expected a nonempty literal list of natural numbers")
    return [int(x.strip()) for x in contents.split(",")]


def small_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if sieve[q]:
            first = q*q
            sieve[first::q] = bytes((limit-first)//q+1)
    return [n for n,v in enumerate(sieve) if v]


def factor(n, primes):
    result = {}
    remaining = n
    for q in primes:
        if q*q > remaining:
            break
        while remaining % q == 0:
            result[q] = result.get(q, 0) + 1
            remaining //= q
    if remaining > 1:
        result[remaining] = result.get(remaining, 0) + 1
    if prod(q**e for q,e in result.items()) != n:
        raise ValueError(f"Incomplete factorization of {n}")
    return result


def realization(archive):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Frozen catalogue archive mismatch")
    with ZipFile(archive) as z:
        source = z.read(INPUTS).decode("utf-8")
        law = z.read(COVER).decode("utf-8")
    blocks = re.findall(r"primeBlock(\d+) : List Nat := \[([^\]]+)\]", source)
    if [int(i) for i,_ in blocks] != list(range(20)):
        raise ValueError("Unexpected catalogue block order")
    ps = [p for _,values in blocks for p in natural_list(values)]
    match = re.search(r"def baseline : List Nat := \[([^\]]+)\]", law)
    if not match:
        raise ValueError("Original baseline definition is missing")
    baseline = natural_list(match[1])
    if len(ps)!=305 or ps!=sorted(set(ps)) or ps[0]<2 or ps[-1]>10**12:
        raise ValueError("Invalid source catalogue")
    if not set(baseline) <= set(ps) or len(baseline) != 10:
        raise ValueError("Unexpected baseline")
    small = small_primes(isqrt(max(ps)+1))
    rows, depths, children = [], {}, {}
    for p in ps:
        if any(p % q == 0 for q in takewhile(lambda q:q*q<=p, small)):
            raise ValueError(f"Composite catalogue value {p}")
        if p in baseline:
            depths[p] = 0
            continue
        factors = factor(p+1, small)
        a,b = factors.pop(2,0),factors.pop(41,0)
        qs = sorted(factors)
        if not (18128 < p and a > 0 and all(
                factors[q]==1 and 1303<=q<p and q in depths for q in qs)):
            raise ValueError(f"Smaller-prime successor law fails at {p}")
        if 2**a * 41**b * prod(qs) != p+1:
            raise ValueError(f"Successor mismatch at {p}")
        depths[p]=1+max((depths[q] for q in qs), default=0)
        children[p]=qs
        rows.append([p,a,b,qs,depths[p]])
    banned={41983:0}
    for p,qs in children.items():
        if any(q in banned for q in qs):
            banned[p]=1+min(banned[q] for q in qs if q in banned)
    survivors=set(ps)-set(banned)
    if 53791 not in survivors or any(q not in survivors for p in survivors for q in children.get(p,[])):
        raise ValueError("The retained support is not closed under its ordinary factors")
    return {"source_archive_sha256":ARCHIVE_SHA256, "baseline":baseline,
            "row_fields":["p","v2(p+1)","v41(p+1)","ordinary_children","depth"],
            "rows":rows,"depth_histogram":dict(sorted(Counter(depths.values()).items())),
            "without_41983":{"survivors":len(survivors),"retains_53791":True,
                             "excluded_by_distance": {k:sorted(p for p,v in banned.items() if v==k)
                                                      for k in sorted(set(banned.values()))}}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    action=parser.add_mutually_exclusive_group()
    action.add_argument("--write",type=Path)
    action.add_argument("--check",type=Path)
    args=parser.parse_args()
    result=realization(args.archive)
    serialized=json.dumps(result,separators=(",",":"))+"\n"
    if args.write:
        args.write.write_text(serialized,encoding="utf-8")
    if args.check and args.check.read_text(encoding="utf-8")!=serialized:
        raise SystemExit("Stored witness differs from recomputation")
    print(f"{len(result['baseline'])+len(result['rows'])} primes verified, "
          f"{len(result['rows'])} successor factorizations, "
          f"{result['without_41983']['survivors']} survive omission of 41983")

