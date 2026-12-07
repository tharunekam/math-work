"""Reconstruct the standalone slope-18 certificate from its kernel-tested source."""
from pathlib import Path
import argparse
import hashlib

root = Path(__file__).resolve().parent
problem = "OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1"
parent = "R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2"
split = "R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1"
old = (root.parent / "single-slope-18" / (problem + ".lean")).read_bytes()
assert hashlib.sha256(old).hexdigest() == "4be35c1b4d7775519dd5ccb18dc8c48c68f6d425b033a574817d4e344915c6b4"
text = old.decode("utf-8")
first = "import OMAReductions." + parent
assert text.splitlines()[0] == first
head, sep, tail = text.partition("\nnamespace OMA." + split + "\n")
assert sep and "theorem main : H1 → OMA." + parent + ".H2" in tail
assert head.rstrip().endswith("end W854.SingleRank18")
head = head.replace(first + "\n", "import OMAReductions." + split + "\n", 1)
result = (head.rstrip() + "\n\ntheorem OMA.solution : OMA." + split +
          ".H2 := W854.SingleRank18.slope18\n").encode("utf-8")
assert len(result) <= 512 * 1024
out = root / "proofs" / (problem + ".H2.lean")
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
if parser.parse_args().check:
    assert out.read_bytes() == result
else:
    out.parent.mkdir(exist_ok=True)
    out.write_bytes(result)
