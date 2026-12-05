"""Emit the full packed-product certificate and rank theorem for one input packet."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "blocks"))
from endpoints import render_endpoints


def tree(points):
    if not points or points != sorted(set(points)) or points[0] != 0:
        raise ValueError("expected increasing offsets from zero")
    if len(points) == 1:
        return ".leaf"
    split = len(points) // 2
    delta = points[split]
    left = tree(points[:split])
    right = tree([x - delta for x in points[split:]])
    return f"(.node {delta} {left} {right})"


def source(data, digest):
    points = data["marks"]
    if points[0] != 0:
        raise ValueError("the endpoint certificate expects a mark at zero")
    statement, endpoints = render_endpoints(data)
    maximum = points[-1]
    width = len(points).bit_length()
    depth = max(0, maximum - 1).bit_length()
    mirrored = [maximum - x for x in reversed(points)]
    horizon = data["horizon"]
    namespace = f"W96PackedH{horizon}"
    if horizon != 10 or data.get("coefficient", data.get("coefficient_numerator")) != 1:
        raise ValueError("the exact optimum conclusion is specialized to H10, coefficient one")
    return f"""import W96PackedTree
import W96FiniteOrder

/-! One-product certificate for the exact dyadic Sidon tuple. Input SHA-256 {digest}. -/

namespace {namespace}
open W96PackedTree

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def ruler : Tree := {tree(points)}

def mirror : Tree := {tree(mirrored)}

def marks : List ℕ := ruler.marks

theorem product_check : check ruler mirror {maximum} {width} {depth} = true := by decide +kernel

theorem sidon : IsSidon {{x : ℕ | x ∈ marks}} := by
  apply isSidon_of_check ruler mirror {maximum} {width} {depth}
  · decide +kernel
  · decide +kernel
  · have all : ruler.marks.all (fun x => decide (x ≤ {maximum})) = true := by decide +kernel
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp all x hx)
  · decide +kernel
  · exact product_check

{endpoints}

/-- The original finite predicate holds for all levels up to ten simultaneously. -/
theorem «prefix» : {statement} := prefix_of_sidon sidon

theorem feasible_iff_positive {{H D : ℕ}} (hH : H ≤ 10) :
    W69Compact.Prefix (fun k => 2^k) (fun k => D*(k+1)*(2^k)^2) H ↔ 0 < D :=
  W96FiniteOrder.feasible_iff_positive_of_witness hH (prefix_of_sidon sidon)

end {namespace}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = args.packet.read_bytes()
    args.output.write_text(source(json.loads(data), hashlib.sha256(data).hexdigest()))
