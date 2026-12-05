import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import ThirteenMatchingsCore

namespace Erdos132.ThirteenMatchings

open Finset
abbrev Vertex := Fin 13

def edgeCode (ij : Vertex × Vertex) : Nat := (2^ij.1.val) ||| (2^ij.2.val)
def kept (v : Nat) : Finset Vertex := univ.filter fun i => v.testBit i.val = false
def edgePairs (S : Finset Vertex) (e : Nat) : Finset (Vertex × Vertex) :=
  S.offDiag.filter fun ij => edgeCode ij = e
def fixed : List Nat := [3,12,48,192]

def MaskFacts (v : Nat) : Prop :=
  (kept v).card = 9 ∧ (∀ e ∈ fixed, disjoint v e = false) ∧
  ∀ i j : Vertex, disjoint v (edgeCode (i,j)) = true ↔ i ∈ kept v ∧ j ∈ kept v

/-- A finite test for whether all four fixed edges meet a transversal, and
whether the bit-mask operation agrees with restricting the two endpoints. -/
def checkMask (v : Nat) : Bool :=
  decide ((kept v).card = 9) && fixed.all (fun e => !disjoint v e) &&
  decide (∀ i j : Vertex, disjoint v (edgeCode (i,j)) = true ↔ i ∈ kept v ∧ j ∈ kept v)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem mask_facts {v : Nat} (hv : v ∈ transversals) : MaskFacts v := by
  have all : transversals.all checkMask = true := by decide
  have h := List.all_eq_true.mp all v hv
  simp only [checkMask,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨card,each⟩,pairs⟩ := h
  refine ⟨card,?_,pairs⟩
  intro e he
  have hit := List.all_eq_true.mp each e he
  simpa using hit

theorem base_edges {e : Nat} (he : e ∈ edges) : (edgePairs univ e).card = 2 := by
  have all : edges.all (fun t => decide ((edgePairs univ t).card=2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all e he)

/-- Restriction to a transversal retains or removes both orientations of
every edge with a given mask. -/
theorem restrict_edges {v : Nat} (hv : v ∈ transversals) (e : Nat) :
    edgePairs (kept v) e = if disjoint v e then edgePairs univ e else ∅ := by
  have facts := (mask_facts hv).2.2
  ext ⟨i,j⟩
  by_cases h : disjoint v e = true
  · rw [if_pos h]
    constructor
    · intro hp
      obtain ⟨edge,code⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp edge).2.2⟩,code⟩
    · intro hp
      obtain ⟨edge,code⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := (facts i j).mp (code.symm ▸ h)
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hj,(mem_offDiag.mp edge).2.2⟩,code⟩
  · rw [if_neg h]
    simp only [notMem_empty,iff_false]
    intro hp
    obtain ⟨edge,code⟩ := mem_filter.mp hp
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp edge
    exact h (code ▸ (facts i j).mpr ⟨hi,hj⟩)

theorem directed_count {v e : Nat} (hv : v ∈ transversals) (he : e ∈ edges) :
    (edgePairs (kept v) e).card = if disjoint v e then 2 else 0 := by
  rw [restrict_edges hv]
  by_cases h : disjoint v e = true <;> simp [h,base_edges he]

end Erdos132.ThirteenMatchings

#print axioms Erdos132.ThirteenMatchings.mask_facts
#print axioms Erdos132.ThirteenMatchings.base_edges
#print axioms Erdos132.ThirteenMatchings.restrict_edges
#print axioms Erdos132.ThirteenMatchings.directed_count
