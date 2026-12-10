"""Specialize the exact finite-window remainder theorem to an audited coverage list."""
import argparse, json
from pathlib import Path

def render(module, theorem, indices):
    assert 0 < len(indices) <= 990 and sorted(set(indices)) == indices
    assert min(indices)>=0 and max(indices)<990
    src=f"""import {module}

namespace OMA.E107Remaining
open E107ExactAccess

def verifiedIndices : List Nat := {indices}

theorem verified_dispatch : ∀ k ∈ verifiedIndices, e107DispatchCase k :=
  OMA.E107CompactProof.{theorem}

def remainingAt (s n : Nat) : List Nat :=
  ((List.range n).map (fun j => s + j)).filter (fun k => !(verifiedIndices.contains k))

theorem range_iff_remaining (s n : Nat) :
    E107Window e107DispatchCase s n ↔
      ∀ k ∈ remainingAt s n, e107DispatchCase k := by
  constructor
  · intro h k hk
    have hm := (List.mem_filter.mp hk).1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact h ⟨j, List.mem_range.mp hj⟩
  · intro h j
    by_cases hv : s + j.val ∈ verifiedIndices
    · exact verified_dispatch _ hv
    · apply h
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, ?_⟩
      simp [hv]

#print axioms verified_dispatch
#print axioms range_iff_remaining
"""
    for group,s in enumerate(range(0,990,256),1):
        n=min(256,990-s)
        count=n-sum(s<=i<s+n for i in indices)
        src+=f"""
theorem window{group}_iff :
    E107Window e107DispatchCase {s} {n} ↔
      ∀ k ∈ remainingAt {s} {n}, e107DispatchCase k :=
  range_iff_remaining {s} {n}

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem remaining{group}_count : (remainingAt {s} {n}).length = {count} := by
  decide +kernel

#print axioms window{group}_iff
#print axioms remaining{group}_count
"""
    src+="""
theorem finish_from_four_remainders
    (a : ∀ k ∈ remainingAt 0 256, e107DispatchCase k)
    (b : ∀ k ∈ remainingAt 256 256, e107DispatchCase k)
    (c : ∀ k ∈ remainingAt 512 256, e107DispatchCase k)
    (d : ∀ k ∈ remainingAt 768 222, e107DispatchCase k) :
    ∀ i : Fin 990, e107DispatchCase i.val := by
  have left : E107Window e107DispatchCase 0 512 :=
    e107WindowJoin (s := 0) (n := 256) (m := 256)
      (window1_iff.mpr a) (window2_iff.mpr b)
  have right : E107Window e107DispatchCase 512 478 :=
    e107WindowJoin (s := 512) (n := 256) (m := 222)
      (window3_iff.mpr c) (window4_iff.mpr d)
  have all : E107Window e107DispatchCase 0 990 :=
    e107WindowJoin (s := 0) (n := 512) (m := 478) left right
  intro i
  simpa only [Nat.zero_add] using all i

#print axioms finish_from_four_remainders
"""
    return src+"\nend OMA.E107Remaining\n"

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--coverage",type=Path,required=True)
    ap.add_argument("--import-module",required=True)
    ap.add_argument("--theorem",required=True)
    ap.add_argument("--output",type=Path,required=True)
    a=ap.parse_args()
    for name in [a.import_module,a.theorem]:
        if not name.isidentifier() or not name.isascii():raise ValueError("Invalid Lean name")
    info=json.loads(a.coverage.read_bytes())
    with a.output.open("x") as f:f.write(render(a.import_module,a.theorem,info["cases"]))
