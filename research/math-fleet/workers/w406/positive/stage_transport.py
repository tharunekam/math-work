"""Stage the generic row transport against the exact W114 and W406 numeric definitions.

Inputs are explicit immutable Lean files. The output is the checked CatalogueCore source;
use the earlier ArchiveAgreement receipt to prepare both PositiveNat module objects first.
"""
import argparse
import hashlib
import re
from pathlib import Path

CLASSIFIER_NAMES = ["primList","PRIM","P100","BOUND128","MGREEDY","M2GREEDY","powMod","isCompSlow","smallComp","w47FactorBins","w47BloomA","w47BloomB","w47Gcd","w47Bit","w47Residual","isComp"]
CORE_SHA256 = "87d7ed38b40dc39f0e5ad98839e64763604585d89c6f0761f5bf37b5125645a8"
W114_SHA256 = "b9f6e3b61d2f3e850ba21574e6fd03eae5fd3b34d94ff0fbc447fa8edbdc0dda"
OUTPUT_SHA256 = "0c95b991310c89f5b67cb98d1d37e4e08ba89ba2f271527a9bcd345c896dfba4"

def checked(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"unexpected immutable input at {path}")
    return raw.decode()

def definition(source, name):
    # W114 separates consecutive declarations with a blank line at column zero.
    pattern = r"^private def " + re.escape(name) + r"\b[\s\S]*?(?=\n\n(?:[^ \n]|$))"
    matches = re.findall(pattern, source, flags=re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"expected one declaration of {name}")
    return matches[0]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, help="the original W406 generated CatalogueCore.lean")
    parser.add_argument("registered", type=Path, help="W114 development/ZeroThree.lean at 65636a52")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    catalogue = checked(args.catalogue, CORE_SHA256)
    official = checked(args.registered, W114_SHA256)
    blocks = []
    for name in CLASSIFIER_NAMES:
        block = definition(official, name)
        if block != definition(catalogue, name):
            raise ValueError(f"the archived classifier differs from W114 at {name}")
        blocks.append(block)
    alias = "abbrev compositeTest := isComp"
    if official.splitlines().count(alias) != 1:
        raise ValueError("missing or ambiguous public W114 classifier alias")
    proof = Path(__file__).with_name("CatalogueTransport.lean.inc").read_text()
    raw = (catalogue + "\nnamespace MathFleet.W114.ZeroThree\n" + "\n\n".join(blocks) +
           "\n" + alias + "\nend MathFleet.W114.ZeroThree\n" + proof).encode()
    if hashlib.sha256(raw).hexdigest() != OUTPUT_SHA256:
        raise ValueError("generated source does not match the verified kernel input")
    args.output.parent.mkdir(exist_ok=True, parents=True)
    args.output.write_bytes(raw)

if __name__ == "__main__":
    main()
