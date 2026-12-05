"""Test the existing exact two-base bounds with a specified lower bound on the third prime."""
import argparse
from fractions import Fraction as Q
import importlib.util
from pathlib import Path


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(file))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("bits", type=int)
    parser.add_argument("part", choices=["low", "high"])
    args = parser.parse_args()
    rt = load("two_base", "unknown-fermat-rank-two-certificate.py")
    cover = load("cover", "unknown-fermat-digit-cover.py")
    rt.FMIN = 2**args.bits + 1
    if args.bits == 65:
        R, S, L = 2**32, 2**65+1, 2**20
        assert Q(3,4)*(1+Q(1,R))*(1-Q(2,3*(R-1))-Q(R,(R-1)*(S-1))) > Q(3,4)+Q(1,4*S)
        delta = Q(1,2**127) + Q(L,(L-1)*(S-1))
        assert Q(1,L-1) + delta < Q(1,2**19)
        assert Q(3,4)/(1-Q(1,R))*(1+Q(1,2**16))*(1-Q(1,2**19)) > Q(3,4)+Q(1,4*S)
        assert Q(L,L-1)+R*delta < 2
        assert Q(1,3)+Q(L,L-1)+R**2*delta+2+Q(R,S) < 4
    if args.part == "low":
        candidates = [r for r in rt.primes_up_to(2**20) if r >= 5]
    else:
        candidates = []
        for j in range(20, 32):
            for parity, residue in ((0, 1), (1, 5)):
                for left, right in cover.merged_intervals(j, parity):
                    for r in range(left + (residue - left) % 6, right + 1, 6):
                        if all(r % small for small in (5,7,11,13,17,19,23,29,31,37)) and pow(2,r-1,r)==1:
                            candidates.append(r)
    failures = []
    refined = 0
    for r in candidates:
        if not rt.excludes(r, False)[0]:
            refined += 1
            if not rt.excludes(r, True)[0]:
                failures.append(r)
    print(args.bits, args.part, len(candidates), refined, failures, flush=True)
    if args.bits in (62, 64, 65, 74):
        assert not failures


if __name__ == "__main__":
    main()
