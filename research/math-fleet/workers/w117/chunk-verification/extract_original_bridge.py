"""Recover the original CNF-to-geometry proofs from W02 without duplicating definitions."""
from pathlib import Path
import hashlib
import sys
root, destination = map(Path,sys.argv[1:])
pure=(root/"progress-0030/hitting-formal/modular/checked-through-005/PureCut.lean").read_bytes()
original=(root/"formal/KernelBridge.lean").read_bytes()
core=(root/"progress-2354/hitting-formal/build/HitCore.lean").read_bytes()
def sha(data):
    return hashlib.sha256(data).hexdigest()
if sha(original)!="daa223a2482e4322965db46d8d1d45e60c103af6add3641444db49fa53a4098a" or sha(pure)!="34bb8e47d97a0e0e73f2e085721b21a449beea0d61a0602d97e89489b6627c9c":
    raise ValueError("Original source pin mismatch")
if not pure.startswith(b"import Lean") or not core.startswith(original+pure[len(b"import Lean"):]):
    raise ValueError("Wrong archived bridge or state package")
tail=core[len(original+pure[len(b"import Lean"):]):]
if b"theorem noTriple_of_cnf" not in tail or b"theorem edges_of_cnf" not in tail or b"theorem initial_of_cnf" not in tail:
    raise ValueError("Missing original geometry-to-CNF binding")
destination.mkdir(parents=True,exist_ok=True)
(destination/"KernelBridge.lean").write_bytes(original)
(destination/"OriginalBridge.lean").write_bytes(b"import KernelBridge\nimport PureCut\n"+tail+b"\n#print axioms GreenHitting.noTriple_of_cnf\n#print axioms GreenHitting.edges_of_cnf\n#print axioms GreenHitting.initial_of_cnf\n")
