"""Extract and audit the structural quantifier-lifting proof from the b0a65f43 stock candidate."""
import argparse
import hashlib
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("candidate", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
raw = args.candidate.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "0bf72c31dcc4a1c0ee8cd02c69a6862b12c2f42a4de8268207aa4dcc217126c9"
lines = raw.splitlines(keepends=True)

def get(first, last):
    return b"".join(lines[first - 1:last])

root = "W863RCF."
helpers = root + "Helpers."
names = [root + term for term in (
    "Term", "Formula", "Formula.not", "Formula.ex", "cons", "Term.eval",
    "Formula.Holds", "Formula.IsQF")]
names.extend(helpers + term for term in (
    "Env", "QFDefinable", "QFDefinable.of_formula", "QFDefinable.congr",
    "QFDefinable.fals", "QFDefinable.imp", "EliminatesOne",
    "definable_of_eliminatesOne", "qeFrom", "isQF_qeFrom", "holds_qeFrom"))
declarations = get(2122, 2213) + b"\n" + get(2258, 2294)
trailer = "".join("#print axioms " + name + "\n" for name in names).encode()
proof = (b"import Mathlib.Data.Real.Basic\n\n" + get(2103, 2112) + b"\n" +
         declarations + b"\n" + trailer + b"\n" + get(9400, 9623))
args.output.write_bytes(proof)
print("candidate", hashlib.sha256(raw).hexdigest())
print("declarations", len(declarations), hashlib.sha256(declarations).hexdigest())
print("checked", len(proof), hashlib.sha256(proof).hexdigest())
print("audit declarations", len(names))
