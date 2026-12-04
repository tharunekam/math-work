"""Assemble a pure Lean certificate from DIMACS and a signed preorder branch tree.

CNF and branch variables share the original numbering minus one. The signed
tree is normalized to true-first in the bitstream emitted for W40DPLL.check.
"""
import argparse
from pathlib import Path

def read_clauses(path):
    with path.open() as src:
        header = src.readline().split()
        assert header[:2] == ["p", "cnf"]
        n, rows = map(int, header[2:])
        clauses = []
        for row in src:
            literals = list(map(int, row.split()))
            assert literals.pop() == 0
            assert all(1 <= abs(x) <= n for x in literals)
            # Set one bit per signed literal, without multiplicity.
            mask = 0
            for literal in literals:
                mask |= 1 << (2 * (abs(literal) - 1) + int(literal > 0))
            clauses.append(mask)
        assert len(clauses) == rows
        return clauses

def pack_tree(entries):
    children = []
    for value in reversed(entries):
        if value == 0:
            children.append((0, 1, 1))
            continue
        first, second = children.pop(), children.pop()
        if value < 0:
            first, second = second, first
        assert 1 <= abs(value) <= 1024
        left, lw, ld = first
        right, rw, rd = second
        tag = 1 + 2 * (abs(value) - 1)
        children.append((tag | left << 11 | right << (11 + lw),
                         11 + lw + rw, 1 + max(ld, rd)))
    assert len(children) == 1
    bits, width, depth = children.pop()
    return [(bits >> j) % 2**512 for j in range(0, width, 512)], depth

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cnf",type=Path)
    p.add_argument("tree",type=Path)
    p.add_argument("output",type=Path)
    args = p.parse_args()
    clauses = read_clauses(args.cnf)
    chunks, depth = pack_tree(list(map(int,args.tree.read_text().split())))
    root = Path(__file__).resolve().parent
    framework = (root / "../../dpll/DPLL.lean").read_text().split("def smokeAssign")[0]
    framework = framework.replace("import Mathlib","import Init") + "end W40DPLL\n"
    propagation = (root / "MaskPropagation.lean").read_text().split("#print")[0]
    propagation = propagation.removeprefix("import Init")
    def hexlist(values):
        return "[\n" + ",\n".join(hex(v) for v in values) + "\n]"
    proof = """
namespace W40MaskCase
def cs : List Nat := CLAUSES
def cert : List Nat := CHUNKS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : W40DPLL.accepts W40Mask.assign (W40Mask.close cs 128) DEPTH cert 0 = true := by
  decide +kernel

theorem impossible (v : Nat → Bool) : ¬ W40Mask.FormulaSat v cs := by
  intro hf
  exact W40DPLL.accepts_sound _ _ v (W40Mask.Fits v)
    (fun _ _ _ => W40Mask.assign_sound)
    (W40Mask.close_sound hf 128) DEPTH cert 0 checked (W40Mask.empty_fits v)
end W40MaskCase
#print axioms W40MaskCase.impossible
""".replace("CLAUSES", hexlist(clauses)).replace("CHUNKS", hexlist(chunks)).replace("DEPTH",str(depth))
    args.output.write_text(framework+propagation+proof)
if __name__ == "__main__":
    main()
