#!/usr/bin/env python3
"""Apply the eleven reviewed warning-only edits to an authenticated H3 source.

This does not prove the two Boolean computations or the registered H3 theorem.
Only the two exact archived inputs below are accepted. All replacements occur
in documentation or already-checked proof bodies; declarations are unchanged.
"""

import hashlib
import sys
from pathlib import Path

INPUTS = {
    "119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14": "prefix",
    "2341eac2bff3d81eec8fec4cf2a36c0db10587ab0d8f7150f56b510bb6ff9ea8": "full",
}

# One-based positions in the authenticated source, before adding documentation.
EDITS = [
    (444, "apply value_le (by change 0 < 2*x-4; omega) (by change 0 < x-4; omega)",
     "apply value_le (by omega) (by omega)"),
    (487, "simp [priced,Fraction.ratProduct,pos,Rat.mul_one]",
     "simp [priced,Fraction.ratProduct,pos]"),
    (1728, "simp_all [prodBy,Rat.one_mul]", "simp_all [prodBy]"),
    (1734, "simp [prodBy,ih,Rat.one_mul]", "simp [prodBy,ih]"),
    (1773, "congr 1 <;> omega", "congr 1; omega"),
    (2369, "rw [ih,scan] <;> (split <;> cases trial L d v P <;> rfl)", "rw [ih,scan]"),
    (5661, "simp [reciprocalSum,init,Rat.add_zero]", "simp [reciprocalSum,init]"),
    (5759, "simp [correction,Z,Nat.two_pow_pos]", "simp [correction,Z]"),
    (6025, "simp [product,h,ih vt,Rat.one_mul]", "simp [product,h,ih vt]"),
    (6478, "simp [Nat.le_min, List.mem_cons, hd, and_assoc]",
     "simp [List.mem_cons, hd, and_assoc]"),
]

DOC = """/-!
# Conditional bridge for the registered Erdős 1052 H3 target

The ordinary and six-hole verification obligations remain explicit assumptions.
This copy preserves the original mathematics and removes documented style warnings.
Original proof and repairs: witeg4, d425, 58f9, 53e6, ccd4, e6b4 and contributors;
archive authentication: da78. Warning repair: sess-20261211-2239-0366.
-/

"""


def repair(source: bytes) -> bytes:
    digest = hashlib.sha256(source).hexdigest()
    if digest not in INPUTS:
        raise ValueError(f"Unrecognized archived source: {digest}")
    text = source.decode("utf-8")
    lines = text.splitlines(keepends=True)
    for number, before, after in EDITS:
        line = lines[number - 1]
        if line.count(before) != 1:
            raise ValueError(f"Reviewed proof-body edit does not match line {number}")
        lines[number - 1] = line.replace(before, after, 1)
    if not lines[0].startswith("import OMAReductions."):
        raise ValueError("First canonical import changed")
    if lines[1] != "import Mathlib.Tactic.NormNum.Prime\n" or lines[2] != "\n":
        raise ValueError("Import or documentation insertion boundary changed")
    lines.insert(3, DOC)
    result = "".join(lines).encode("utf-8")
    marker = b"\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\ntheorem OMA.solution : "
    if INPUTS[digest] == "full":
        if source.count(marker) != 1 or result.count(marker) != 1:
            raise ValueError("Final theorem boundary changed")
        if source.split(marker, 1)[1] != result.split(marker, 1)[1]:
            raise ValueError("Final theorem or its two undischarged computations changed")
    elif b"theorem OMA.solution" in result:
        raise ValueError("Conditional prefix unexpectedly contains a final solution")
    return result


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: repair_prefix.py ORIGINAL OUTPUT")
    original, output = map(Path, sys.argv[1:])
    result = repair(original.read_bytes())
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(result)
    print(hashlib.sha256(result).hexdigest(), output)
