"""Emit Lean data and kernel computations for the descending residue certificates."""

import argparse
import json
from pathlib import Path


def shifts_by_value(limit):
    fib = [0, 1]
    while fib[-1] <= limit:
        fib.append(fib[-1] + fib[-2])
    by_value = {}
    for s in range(2, len(fib)):
        for t in range(2, len(fib)):
            h = fib[s] + fib[t] ** 2
            if h <= limit and (fib[s] % 2 or fib[t] % 2):
                by_value.setdefault(h, (h, s, t))
    return by_value


def lean_list(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def array(lines):
    return "#[\n  " + ",\n  ".join(lines) + "\n]"


def merge_ranges(name, predicate, segments):
    out = []
    while len(segments) > 1:
        next_segments = []
        for i in range(0, len(segments), 2):
            lo, mid, left = segments[i]
            if i + 1 == len(segments):
                next_segments.append(segments[i])
                break
            lo_right, hi, right = segments[i + 1]
            assert lo_right == mid
            symbol = f"{name}_{lo}_{hi}"
            out.append(f"""
theorem {symbol} : CheckedRange (fun i => {predicate} i = true) {lo} {hi} :=
  CheckedRange.merge {left} {right}
""")
            next_segments.append((lo, hi, symbol))
        segments = next_segments
    return "".join(out), segments[0][2]


def range_certificate(name, predicate, count, width, start=0):
    out, segments = [], []
    for lo in range(start, start + count, width):
        hi = min(lo + width, start + count)
        symbol = f"{name}_{lo}_{hi}"
        out.append(f"""
theorem {symbol} : CheckedRange (fun i => {predicate} i = true) {lo} {hi} :=
  checkedRange_of_all {predicate} {lo} {hi - lo} (by decide +kernel)
""")
        segments.append((lo, hi, symbol))
    merge, result = merge_ranges(name, predicate, segments)
    return "".join(out) + merge, result


def emit_large_graph(graph, ns, destination):
    """Check large arrays in independent modules so kernel memory stays bounded."""
    order = []

    def write(unit, imports, declarations):
        header = "module\n\nprelude\n" + "".join(f"public import {i}\n" for i in imports)
        header += f"""@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.{ns}
open A154258.ResidueCertificate
"""
        destination.with_name(unit + ".lean").write_text(
            header + declarations + f"\nend A154258.ResidueCertificate.{ns}\n", encoding="utf-8")
        order.append(unit)

    states, forbidden = graph["states"], graph["bad"]
    width = 96
    # Each block contains fixed-width records. A list uses nonzero digits (index
    # plus one) so zero terminates it. The Lean kernel checks every decoded node.
    def pack(values, bits):
        return sum(value << (bits * index) for index, value in enumerate(values))

    def table(values, bits):
        return array(hex(pack(values[lo:lo + width], bits)) for lo in range(0, len(values), width))

    atom_bits = max(1, len(graph["atoms"]).bit_length())
    child_bits = max(1, len(states).bit_length())
    row_bits = max(1, (len(forbidden) - 1).bit_length())
    assumption_len = max(map(len, (v[0] for v in states)))
    children_len = max(map(len, (v[2] for v in states)))
    forbidden_len = max(map(len, forbidden))
    assumption_bits = max(1, atom_bits * assumption_len)
    forbidden_bits = max(1, atom_bits * forbidden_len)
    record_bits = assumption_bits + row_bits + child_bits * children_len

    def pack_list(indices, bits):
        return pack([index + 1 for index in indices], bits)

    state_words = [pack_list(assumptions, atom_bits) + (r << assumption_bits)
                   + (pack_list(children, child_bits) << (assumption_bits + row_bits))
                   for assumptions, r, children in states]
    reject_words = [pack_list(indices, atom_bits) for indices in forbidden]
    data_unit = ns + "Data"
    write(data_unit, ["CheckedRanges"], f"""
    def stateBlocks : Array Nat := {table(state_words, record_bits)}
    def rejectBlocks : Array Nat := {table(reject_words, forbidden_bits)}
""")
    indexed = ns + "Index"
    count, root = len(forbidden), graph["root"]
    cond = array(f"⟨{p},{r}⟩" for p, r in graph["atoms"])
    write(indexed, [data_unit, "Init.Data.Nat.Bitwise.Basic"], f"""
    def atoms : Array Condition := {cond}
    def slot (bits i word : Nat) : Nat := (word >>> (bits*i)) % (2^bits)
    def indices (bits : Nat) : Nat → Nat → List Nat
      | 0, _ => []
      | fuel+1, z => if z=0 then [] else (z%(2^bits)-1) :: indices bits fuel (z >>> bits)
    def rowId (i : Nat) : Fin {count} := ⟨i % {count}, Nat.mod_lt _ (by decide)⟩
    def conflicts (j : Fin {count}) : List Condition :=
      let code := slot {forbidden_bits} (j.val % {width}) (rejectBlocks[j.val / {width}]!)
      (indices {atom_bits} {forbidden_len} code).map fun i => atoms[i]!
    def node (i : Nat) : Node :=
      let code := slot {record_bits} (i % {width}) (stateBlocks[i / {width}]!)
      let assumptions := indices {atom_bits} {assumption_len} (code % (2^{assumption_bits}))
      let r := (code >>> {assumption_bits}) % (2^{row_bits})
      let children := indices {child_bits} {children_len} (code >>> {assumption_bits + row_bits})
      ⟨assumptions.map (fun a => atoms[a]!), r, children⟩
    def validNode (i : Nat) : Bool := verifyNode node (fun a => conflicts (rowId a)) i
""")
    checks, segments = [], []
    leaf_width = 16
    for lo in range(0, len(states), leaf_width):
        hi = min(lo + leaf_width, len(states))
        unit = ns + f"Nodes{lo:04d}"
        proofs, root_proof = range_certificate("steps", "validNode", hi - lo, leaf_width, lo)
        write(unit, [indexed], proofs)
        checks.append(unit)
        segments.append((lo, hi, root_proof))
    merge, final = merge_ranges("steps", "validNode", segments)
    write(ns + "Graph", checks, merge + f"""
theorem allNodes (i : Nat) (bound : i ≤ {root}) : validNode i = true :=
  {final} i (Nat.zero_le _) (by omega)
theorem rootEmpty : (node {root}).assumptions = [] := by decide +kernel
theorem covered (n : Nat) : ∃ i, ∀ a ∈ conflicts (rowId i), ¬holds n a :=
  accepted_covers node (fun a => conflicts (rowId a)) {root} allNodes rootEmpty n
#print axioms covered
""")
    return order


def emit(k, parity, graph, destination):
    atoms, rows, nodes = graph["atoms"], graph["rows"], graph["states"]
    count, size, root = len(rows), len(nodes), graph["root"]
    assert size == root + 1
    limit = max(map(max, rows))
    stamps = shifts_by_value(limit)
    conditions = array(f"⟨{p},{r}⟩" for p, r in atoms)
    tuples = array(array(f"({h},{s},{t})" for h, s, t in map(stamps.__getitem__, row))
                   for row in rows)
    forbidden = array(lean_list(items) for items in graph["bad"])
    states = array(f"({lean_list(items)},{row},{lean_list(children)})"
                   for items, row, children in nodes)
    row_proofs, row_result = range_certificate("rows", "validRow", count, 4)
    node_proofs, node_result = range_certificate("steps", "validNode", size, 16)
    ns = f"Catalog{k}Parity{parity}"
    destination.with_name(ns + "Graph.lean").write_text(f"""module

prelude
public import CheckedRanges
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.{ns}
open A154258.ResidueCertificate

def atoms : Array Condition := {conditions}
def rejected : Array (List Nat) := {forbidden}
def states : Array (List Nat × Nat × List Nat) := {states}

def rowId (i : Nat) : Fin {count} := ⟨i % {count}, Nat.mod_lt _ (by decide)⟩
def conflicts (j : Fin {count}) : List Condition := rejected[j.val]!.map fun i => atoms[i]!
def node (i : Nat) : Node :=
  let v := states[i]!
  ⟨v.1.map (fun a => atoms[a]!), v.2.1, v.2.2⟩
def validNode (i : Nat) : Bool := verifyNode node (fun a => conflicts (rowId a)) i
{node_proofs}
theorem allNodes (i : Nat) (bound : i ≤ {root}) : validNode i = true :=
  {node_result} i (Nat.zero_le _) (by omega)

theorem rootEmpty : (node {root}).assumptions = [] := by decide +kernel

theorem covered (n : Nat) : ∃ i, ∀ a ∈ conflicts (rowId i), ¬holds n a :=
  accepted_covers node (fun a => conflicts (rowId a)) {root} allNodes rootEmpty n

#print axioms covered
end A154258.ResidueCertificate.{ns}
""", encoding="utf-8")
    destination.write_text(f"""import ResidualCatalog
import {ns}Graph

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.{ns}
open A154258.ResidueCertificate

def tuples : Array (Array CandidateStamp) := {tuples}
def stamp (j : Fin {count}) (i : Fin {k}) : CandidateStamp := (tuples[j.val]!)[i.val]!
def validRow (i : Nat) : Bool := decide (RowFacts {k} {parity} {limit} (stamp (rowId i)) (conflicts (rowId i)))
{row_proofs}
theorem conclusion (n : Nat) (size : {limit}+3≤n) (parity : n%2={parity}) :
    CandidateConclusion {k} {limit} n := by
  apply from_accepted_catalog rowId stamp conflicts node {root} allNodes rootEmpty _ size parity
  intro j
  have h := {row_result} j.val (Nat.zero_le _) j.isLt
  have facts : RowFacts {k} {parity} {limit} (stamp (rowId j.val)) (conflicts (rowId j.val)) :=
    of_decide_eq_true h
  have same : rowId j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [same] using facts

#print axioms conclusion
end A154258.ResidueCertificate.{ns}
""", encoding="utf-8")

    if size > 512:
        return emit_large_graph(graph, ns, destination)
    return [ns + "Graph"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    ordered = []
    for key, graph in json.loads(args.certificate.read_text()).items():
        k, parity = map(int, key.split("-"))
        ordered.extend(emit(k, parity, graph, args.output / f"Catalog{k}Parity{parity}.lean"))
    (args.output / "graph-order.txt").write_text("\n".join(ordered) + "\n")
