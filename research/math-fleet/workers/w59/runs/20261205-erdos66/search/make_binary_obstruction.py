"""Render a checked split-tree obstruction as a Lean proposition about ordinary sumRep."""
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import sys

from verify_binary_cut import verify

source_path, tree_path = map(Path, sys.argv[1:])
with redirect_stdout(sys.stderr):
    verify(source_path, tree_path)
source = json.loads(source_path.read_bytes())
receipt = json.loads(tree_path.read_bytes())
cut = receipt["fixed_below"]
target = receipt["horizon"]
length = target - cut
source_horizon = source["horizon"]
points = [x for x in source["elements"] if x < cut]
width = max(1, len(points).bit_length())
packed = sum(1 << (width * x) for x in points) ** 2
mask = sum(1 << x for x in points if x < length)
rows = set()


def collect(node):
    if "split" in node:
        collect(node["zero"])
        collect(node["one"])
    else:
        rows.update(i for k in ("lower", "upper") for i, _ in node[k])


collect(receipt["tree"])
indices = sorted(rows)
count = len(indices)
arrays = []
nodes = []


def display_array(values):
    return "#[" + ", ".join(map(str, values)) + "]"


def literal(node):
    if "split" in node:
        zero = literal(node["zero"])
        one = literal(node["one"])
        body = f".split ⟨{node['split'] - cut},by decide⟩ {zero} {one}"
    else:
        weights = []
        for field in ("lower", "upper"):
            weights_for_row = dict(node[field])
            name = f"weights{len(arrays)}"
            data = display_array(weights_for_row.get(i, 0) for i in indices)
            arrays.append(f"private def {name} : Array ℕ := {data}")
            weights.append(f"(fun i => {name}[i.val]!)")
        body = ".leaf " + " ".join(weights)
    name = f"node{len(nodes)}"
    nodes.append(f"private def {name} : Tree (Fin {count}) (Fin {length}) := {body}")
    return name


root = literal(receipt["tree"])
declarations = "\n\n".join(arrays + nodes)
print(f'''import XLinearRows
import ZZWitness{source_horizon}

/-! Exact binary obstruction for the finite donor at horizon {source_horizon}.
The input tree has SHA-256 {hashlib.sha256(tree_path.read_bytes()).hexdigest()}. -/

open Finset AdditiveCombinatorics BooleanRowDual
open Erdos66Certificates.FrozenRows

namespace Erdos66Certificates.Frozen{cut}

def frozen : Finset ℕ := Witness{source_horizon}.support.filter fun a => a < {cut}

private def mask : ℕ := {hex(mask)}
private def square : ℕ := {hex(packed)}
private def old (n : ℕ) := (square >>> ({width}*n)) &&& {2 ** width - 1}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem packed_eq : packedSupport frozen (2^{width}) ^ 2 = square := by decide +kernel

set_option maxRecDepth 50000 in
private theorem room : frozen.card < 2^{width} := by decide +kernel

private theorem old_eq (n : ℕ) : oldCount frozen n = old n := by
  have h := packed_square_bits frozen {width} n room
  rw [packed_eq] at h
  exact (sumRep_finset_row frozen n).symm.trans h.symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_eq : ∀ k : Fin {length}, k.val ∈ frozen ↔ mask.testBit k.val = true := by
  decide +kernel

private def indices : Array ℕ := {display_array(i - cut for i in indices)}
private def offset (i : Fin {count}) : Fin {length} :=
  ⟨indices[i.val]! % {length}, Nat.mod_lt _ (by decide)⟩

private def matrix (i : Fin {count}) (j : Fin {length}) : ℤ :=
  if j.val ≤ (offset i).val ∧ mask.testBit ((offset i).val-j.val) = true then 1 else 0
private def lo (i : Fin {count}) := lower ({cut}+(offset i).val) (old ({cut}+(offset i).val))
private def hi (i : Fin {count}) := upper ({cut}+(offset i).val) (old ({cut}+(offset i).val))

private theorem matrix_eq (i : Fin {count}) (j : Fin {length}) :
    coefficient frozen (offset i).val j.val = matrix i j := by
  let k : Fin {length} := ⟨(offset i).val-j.val,(Nat.sub_le _ _).trans_lt (offset i).isLt⟩
  have hm : (offset i).val-j.val ∈ frozen ↔ mask.testBit ((offset i).val-j.val)=true := mask_eq k
  simp only [coefficient,matrix,hm]

{declarations}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem valid_tree : Valid matrix lo hi {root} (fun _ => none) := by decide +kernel

/-- No set retaining the donor's membership strictly below {cut} obeys the
dyadic envelope on every row from {cut} through {target - 1}. -/
theorem cannot_extend (A : Set ℕ) (hF : A ∩ Set.Iio {cut} = (frozen : Set ℕ)) :
    ¬ ∀ s : Fin {length}, dyadicRow ({cut}+s.val) (sumRep A ({cut}+s.val)) := by
  intro hrow
  obtain ⟨x,hx⟩ := feasible_of_extension frozen (by decide : {length} ≤ {cut}) hF hrow
  apply infeasible_of_valid matrix lo hi {root} valid_tree
  refine ⟨x,?_⟩
  intro i
  have h := hx (offset i)
  simpa only [matrix_eq,old_eq,lo,hi] using h

end Erdos66Certificates.Frozen{cut}

#print axioms Erdos66Certificates.Frozen{cut}.cannot_extend''')
