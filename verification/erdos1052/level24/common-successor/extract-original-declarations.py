"""Extract just the original declarations used by the common-factor proof.

Usage: python extract.py pinned-fc-1052.lean pinned-canonical-R1.lean OUT
Line ranges refer to the pinned Git blobs below and include both endpoints.
"""
import hashlib
import sys
from pathlib import Path

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def read_pinned(path, sha):
    data = Path(path).read_bytes()
    if blob(data) != sha:
        raise ValueError(f"{path}: expected Git blob {sha}")
    return data.splitlines(keepends=True)

def write(root, name, body):
    target = root / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(body)

fc = read_pinned(sys.argv[1], "8bf54d338ce698892379cac20cec50c8daa6f5c0")
r1 = read_pinned(sys.argv[2], "10c01c7ff558c9e08596993653aaa0a764ad4189")
out = Path(sys.argv[3])
imports = (
    b"import Mathlib.NumberTheory.Fermat\n"
    b"import Mathlib.Data.Nat.Factors\n"
    b"import Mathlib.Algebra.BigOperators.Ring.Finset\n"
    b"import Mathlib.NumberTheory.Divisors\n\n"
)
write(out, "FormalConjectures/ErdosProblems/1052.lean",
      imports + b"".join(fc[27:38]) + b"end Erdos1052\n")
ranges = [(1, 1), (30, 32), (44, 160), (266, 271), (323, 323)]
write(out, "OMAReductions/R_Erdos1052_erdos_1052_R1.lean",
      b"".join(line for lo, hi in ranges for line in r1[lo-1:hi]))
