"""Replay an exact obstruction for a 151-profile using an earlier 149-certificate fragment."""
import argparse
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path, help="the exact previous_source.path at its recorded commit")
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    saved = json.loads(args.receipt.read_bytes())
    raw = args.prior.read_bytes()
    prior = saved["previous_source"]
    if hashlib.sha256(raw).hexdigest() != prior["sha256"]:
        raise ValueError("different earlier certificate")
    origin = json.loads(raw)
    if (origin["cutoff"], origin["length"], origin["profile"]) != (149, 432, prior["profile"]):
        raise ValueError("incorrect original domain")
    node = origin["tree"]
    for p, r in prior["additional_path"]:
        if node["prime"] != p or not 0 <= r < p:
            raise ValueError("incorrect earlier branch")
        node = node["children"][r]
    if node["type"] != "weights":
        raise ValueError("expected an exact integer leaf")
    primes = [p for p in range(2, 152) if all(p % q for q in range(2, p))]
    fixed_primes, residues = saved["target_fixed_primes"], saved["target_profile"]
    if (saved["cutoff"], saved["width"], fixed_primes, residues) != (151, 450, primes[:8], [0,1,0,4,0,0,3,2]):
        raise ValueError("wrong target profile")
    sign, shift = saved["move"]["sign"], saved["move"]["shift"]
    support = {}
    for site, weight in node["sites"]:
        n = sign * site + shift
        if any(n % p == r for p, r in zip(fixed_primes, residues)):
            continue
        if n in support or not 1 <= n <= 450 or type(weight) is not int or weight < 1:
            raise ValueError("invalid transferred site")
        support[n] = weight
    margins = []
    for r in range(151):
        live = {n:w for n, w in support.items() if n % 151 != r}
        slack = sum(live.values())
        for p in primes[8:-1]:
            bins = [0] * p
            for n, w in live.items():
                bins[n % p] += w
            slack -= max(bins)
        if slack <= 0:
            raise ValueError("failed weighted separation")
        margins.append(slack)
    if margins != saved["residue_margins"] or min(margins) != saved["least_margin"]:
        raise ValueError("exact margins differ")
    print(f"{len(support)} weighted positions, all {len(margins)} residues of 151, minimum surplus {min(margins)}")


if __name__ == "__main__":
    main()
