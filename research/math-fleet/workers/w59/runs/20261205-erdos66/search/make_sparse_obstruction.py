"""Render a checked frozen-prefix obstruction as bounded-size Lean modules."""
import argparse
from contextlib import redirect_stdout
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys

import search
from verify_binary_cut import verify
from verify_fractional_boundary import bounds


def weighted_rows(node):
    return node["lower"] + node["upper"]


def leaves(node):
    if "split" not in node:
        yield node
        return
    yield from leaves(node["zero"])
    yield from leaves(node["one"])


def nat(value):
    return hex(value) if value > 99999 else str(value)


@dataclass
class Module:
    name: str
    content: str


class Renderer:
    def __init__(self, source_path, tree_path, chunk_size):
        with redirect_stdout(sys.stderr):
            verify(source_path, tree_path)
        old_horizon, points = search.read(source_path, dyadic=False)
        info = json.loads(tree_path.read_bytes())
        self.target = info["horizon"]
        self.cut = info["fixed_below"]
        self.n = self.target - self.cut
        self.tree = info["tree"]
        self.base = f"Sparse{self.cut}"
        self.donor = old_horizon
        self.digest = hashlib.sha256(tree_path.read_bytes()).hexdigest()
        self.prefix = sorted(p for p in points if p < self.cut)
        self.rows = bounds(points, self.cut, self.target)
        self.short = sum(1 << a for a in self.prefix if a < self.n)
        self.old_width = max(1, len(self.prefix).bit_length())
        self.square = sum(1 << (self.old_width * a) for a in self.prefix) ** 2
        max_weight = max(sum(v for _, v in weighted_rows(node)) for node in leaves(self.tree))
        self.guard = 1 << max(1, max_weight.bit_length())
        self.radix = 2 * self.guard
        self.width = self.radix.bit_length() - 1
        self.guard_word = self.guard * (self.radix**self.n - 1) // (self.radix - 1)
        self.encoded_reverse = sum(1 << (self.width * (self.n - 1 - a))
                                   for a in self.prefix if a < self.n)
        self.offsets = sorted({i for node in leaves(self.tree) for i, _ in weighted_rows(node)})
        self.lookup = {n: i for i, n in enumerate(self.offsets)}
        self.packed_rows = {}
        for n in self.offsets:
            direct = sum(self.radix ** (a - self.cut) for a in self.rows[n][2])
            shifted = self.encoded_reverse >> (self.width * (self.target - 1 - n))
            if direct != shifted:
                raise ValueError(f"packed row mismatch at {n}")
            self.packed_rows[n] = shifted
        self.chunk_size = chunk_size
        self.leaf_count = 0
        self.next_node = 0
        self.chunks = []
        self.groups = {}
        self.sizes = {}
        self.count(self.tree)

    def count(self, node):
        size = 1 if "split" not in node else self.count(node["zero"]) + self.count(node["one"])
        self.sizes[id(node)] = size
        return size

    def base_module(self):
        name = self.base
        ixs = ", ".join(str(n - self.cut) for n in self.offsets)
        return Module(name + "Base", f"""import XLinearRows
import ZZWitness{self.donor}
import ZSparseLeaf
import ZSparseSubcube

/-! Packed one-step row system. Input tree SHA-256 {self.digest}. -/

open Finset AdditiveCombinatorics BooleanRowDual
open Erdos66Certificates.FrozenRows Erdos66Certificates.SparsePack
open Erdos66Certificates.SparseDual Erdos66Certificates.SparseSubcube

namespace Erdos66Certificates.{name}

abbrev Col := Fin {self.n}
abbrev Row := Fin {len(self.offsets)}
def frozen : Finset ℕ := Witness{self.donor}.support.filter fun a => a < {self.cut}
private def smallMask : ℕ := {nat(self.short)}
private def square : ℕ := {nat(self.square)}
private def old (n : ℕ) : ℕ := (square >>> ({self.old_width}*n)) &&& {2**self.old_width - 1}
private def rowOffsets : Array ℕ := #[{ixs}]
def offset (i : Row) : Col := ⟨rowOffsets[i.val]! % {self.n}, Nat.mod_lt _ (by decide)⟩

def coeff (i : Row) (j : Col) : ℕ :=
  if j.val ≤ (offset i).val ∧ smallMask.testBit ((offset i).val-j.val) = true then 1 else 0
def lo (i : Row) := lower ({self.cut}+(offset i).val) (old ({self.cut}+(offset i).val))
def hi (i : Row) := upper ({self.cut}+(offset i).val) (old ({self.cut}+(offset i).val))
def pred (x : Col → Bool) := Feasible (fun i j => (coeff i j : ℤ)) lo hi x

def width : ℕ := {self.width}
def guard : ℕ := {nat(self.guard)}
def guardWord : ℕ := {nat(self.guard_word)}
private def reversed : ℕ := {nat(self.encoded_reverse)}
def rowWord (i : Row) : ℕ := reversed >>> (width*({self.n-1}-(offset i).val))

theorem small (i : Row) (j : Col) : coeff i j ≤ 1 := by
  unfold coeff
  split <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowWord_eq : ∀ i : Row, rowWord i = pack (2^width) (coeff i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardWord_eq : guardWord = pack (2^width) (fun _ : Col => guard) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem packed_eq : packedSupport frozen (2^{self.old_width}) ^ 2 = square := by decide +kernel
set_option maxRecDepth 100000 in
private theorem room : frozen.card < 2^{self.old_width} := by decide +kernel

theorem old_eq (n : ℕ) : oldCount frozen n = old n := by
  have h := packed_square_bits frozen {self.old_width} n room
  rw [packed_eq] at h
  exact (sumRep_finset_row frozen n).symm.trans h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask_eq : ∀ k : Col, k.val ∈ frozen ↔ smallMask.testBit k.val = true := by
  decide +kernel

theorem coeff_eq (i : Row) (j : Col) :
    coefficient frozen (offset i).val j.val = (coeff i j : ℤ) := by
  let k : Col := ⟨(offset i).val-j.val,(Nat.sub_le _ _).trans_lt (offset i).isLt⟩
  have hm : (offset i).val-j.val ∈ frozen ↔ smallMask.testBit ((offset i).val-j.val) = true := mask_eq k
  by_cases h : j.val ≤ (offset i).val ∧ smallMask.testBit ((offset i).val-j.val) = true <;>
    simp [coefficient,coeff,hm,h]

end Erdos66Certificates.{name}

#print axioms Erdos66Certificates.{name}.rowWord_eq
#print axioms Erdos66Certificates.{name}.coeff_eq
""")

    def leaf(self, node, z, o, name):
        signed_word = (self.guard_word + sum(v * self.packed_rows[i] for i, v in node["lower"])
                       - sum(v * self.packed_rows[i] for i, v in node["upper"]))
        coeff = [((signed_word >> (self.width * j)) % self.radix) - self.guard
                 for j in range(self.n)]
        direct = [0] * self.n
        for field, sign in (("lower", 1), ("upper", -1)):
            for row, weight in node[field]:
                for column in self.rows[row][2]:
                    direct[column - self.cut] += sign * weight
        if coeff != direct:
            raise ValueError(f"guarded coefficient mismatch at {name}")
        upper = sum(0 if (z >> j) & 1 else c if (o >> j) & 1 else max(0, c)
                    for j, c in enumerate(coeff))
        required = (sum(v * self.rows[i][0] for i, v in node["lower"])
                    - sum(v * self.rows[i][1] for i, v in node["upper"]))
        if upper != node["box_max"] or required != node["required"] or upper >= required:
            raise ValueError(f"packed certificate arithmetic failed at {name}")
        self.leaf_count += 1
        def terms(side):
            return "[" + ", ".join(f"({self.lookup[i]}, {v})" for i, v in node[side]) + "]"
        return f"""private def {name}L : List (Row × ℕ) := {terms('lower')}
private def {name}U : List (Row × ℕ) := {terms('upper')}
private def {name}V : ℕ := {nat(signed_word)}

theorem {name} : Reject pred {nat(z)} {nat(o)} :=
  rejects coeff small lo hi rowWord {name}L {name}U width guard guardWord {name}V
    (fixedBits {nat(z)} {nat(o)}) (by decide) (by decide) rowWord_eq guardWord_eq
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""

    def tree_text(self, node, z, o, declarations, boundaries=None):
        if boundaries and id(node) in boundaries:
            return boundaries[id(node)]
        number = self.next_node
        self.next_node += 1
        name = f"n{number}"
        if "split" not in node:
            declarations.append(self.leaf(node, z, o, name))
            return name
        j = node["split"] - self.cut
        bit = 1 << j
        if (z | o) & bit:
            raise ValueError("split repeats a fixed coordinate")
        left = self.tree_text(node["zero"], z | bit, o, declarations, boundaries)
        right = self.tree_text(node["one"], z, o | bit, declarations, boundaries)
        declarations.append(f"""theorem {name} : Reject pred {nat(z)} {nat(o)} :=
  reject_split {nat(z)} {nat(o)} {nat(z | bit)} {nat(o | bit)} (⟨{j},by decide⟩ : Col)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) {left} {right}
""")
        return name

    def wrap(self, imports, declarations):
        return (''.join(f"import {s}\n" for s in imports)
                + "\nopen BooleanRowDual AdditiveCombinatorics\n"
                + "open Erdos66Certificates.SparseSubcube Erdos66Certificates.SparseDual\n"
                + "open Erdos66Certificates.FrozenRows\n\n"
                + f"namespace Erdos66Certificates.{self.base}\n\n"
                + "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
                + "\n".join(declarations) + f"\nend Erdos66Certificates.{self.base}\n")

    def boundaries(self, node, z, o):
        if self.sizes[id(node)] <= self.chunk_size:
            yield node, z, o
            return
        j = node["split"] - self.cut
        yield from self.boundaries(node["zero"], z | (1 << j), o)
        yield from self.boundaries(node["one"], z, o | (1 << j))

    def chunk(self, forest):
        name = self.base + f"Chunk{len(self.chunks):04d}"
        declarations = []
        for node, z, o in forest:
            self.groups[id(node)] = self.tree_text(node, z, o, declarations)
        self.chunks.append(name)
        output = self.wrap([self.base + "Base"], declarations)
        for node, _, _ in forest:
            theorem = self.groups[id(node)]
            output += f"\n#print axioms Erdos66Certificates.{self.base}.{theorem}\n"
        return Module(name, output)

    def render(self):
        yield self.base_module()
        forest = []
        count = 0
        for node, z, o in self.boundaries(self.tree, 0, 0):
            size = self.sizes[id(node)]
            if forest and count + size > self.chunk_size:
                yield self.chunk(forest)
                forest, count = [], 0
            forest.append((node, z, o))
            count += size
        if forest:
            yield self.chunk(forest)
        declarations = []
        root = self.tree_text(self.tree, 0, 0, declarations, self.groups)
        declarations.append(f"""/-- Every continuation preserving the donor below {self.cut} violates some target row. -/
theorem cannot_extend (A : Set ℕ) (hF : A ∩ Set.Iio {self.cut} = (frozen : Set ℕ)) :
    ¬ ∀ s : Col, dyadicRow ({self.cut}+s.val) (sumRep A ({self.cut}+s.val)) := by
  intro hrow
  obtain ⟨x,hx⟩ := feasible_of_extension frozen (by decide : {self.n} ≤ {self.cut}) hF hrow
  apply {root}
  refine ⟨x,?_,?_⟩
  · intro i
    have h := hx (offset i)
    simpa only [coeff_eq,old_eq,lo,hi] using h
  · intro k b e
    simp [fixedBits] at e
""")
        output = self.wrap(self.chunks, declarations)
        output += f"\n#print axioms Erdos66Certificates.{self.base}.cannot_extend\n"
        yield Module(self.base + "Final", output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("donor", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--chunk-leaves", type=int, default=16)
    parser.add_argument("--max-total-bytes", type=int, default=2_000_000)
    args = parser.parse_args()
    if args.chunk_leaves < 1 or args.max_total_bytes < 1:
        parser.error("chunk and byte limits must be positive")
    def renderer():
        return Renderer(args.donor, args.certificate, args.chunk_leaves)
    model = renderer()
    manifest = {}
    for part in model.render():
        raw = part.content.encode()
        manifest[part.name] = (len(raw), hashlib.sha256(raw).hexdigest())
    total = sum(n for n, _ in manifest.values())
    if args.output_dir:
        if total > args.max_total_bytes:
            parser.error(f"output would need {total} bytes, exceeding the requested limit")
        args.output_dir.mkdir(parents=True, exist_ok=True)
        for part in renderer().render():
            size, digest = manifest[part.name]
            raw = part.content.encode()
            if len(raw) != size or hashlib.sha256(raw).hexdigest() != digest:
                raise RuntimeError("nondeterministic module rendering")
            target = args.output_dir / (part.name + ".lean")
            target.write_bytes(raw)
    print(json.dumps({"cutoff": model.cut, "leaves": model.leaf_count, "rows": len(model.offsets),
                      "bits_per_coefficient": model.width, "modules": len(manifest),
                      "bytes": total, "largest_module_bytes": max(n for n, _ in manifest.values())}))


if __name__ == "__main__":
    main()
