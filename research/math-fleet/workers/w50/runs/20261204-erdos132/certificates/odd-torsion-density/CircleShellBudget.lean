import Mathlib

namespace Erdos132.CircleShellBudget

open scoped Classical BigOperators

/-- Directed edges contained in a set of maximum outdegree two use at
most two ordered arcs per site. -/
theorem internal {α : Type*} [DecidableEq α] (U : Finset α) (R : α→α→Prop) [DecidableRel R]
    (rows : ∀x∈U,(U.filter (R x)).card≤2) :
    ((U×ˢU).filter (fun e => R e.1 e.2)).card≤2*U.card := by
  classical
  let T (x : α) := (U.filter (R x)).image (fun y => (x,y))
  have sub : (U×ˢU).filter (fun e => R e.1 e.2)⊆U.biUnion T := by
    rintro ⟨x,y⟩ e
    obtain ⟨p,r⟩ := Finset.mem_filter.mp e
    obtain ⟨ux,uy⟩ := Finset.mem_product.mp p
    exact Finset.mem_biUnion.mpr ⟨x,ux,Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨uy,r⟩,rfl⟩⟩
  have step := Finset.card_le_card sub
  have limit : (∑x∈U,(T x).card)≤∑_x∈U,(2:ℕ) :=
    Finset.sum_le_sum (fun x hx => (Finset.card_image_le).trans (rows x hx))
  have size := step.trans (Finset.card_biUnion_le.trans limit)
  simpa [Nat.mul_comm] using size

/-- A length is rare if every noncentral edge is a bounded-degree edge
inside U and every central edge goes to a disjoint shell W. -/
theorem estimate {α : Type*} [DecidableEq α] (A U W : Finset α) (o : α)
    (R : α→α→Prop) [DecidableRel R] (uA : U⊆A) (wA : W⊆A) (apart : Disjoint U W)
    (rows : ∀x∈U,(U.filter (R x)).card≤2)
    (where_edge : ∀x∈A,∀y∈A,x≠y → R x y →
      (x∈U ∧ y∈U) ∨ (x=o ∧ y∈W) ∨ (y=o ∧ x∈W)) :
    (A.offDiag.filter (fun e => R e.1 e.2)).card≤2*A.card := by
  classical
  let I := (U×ˢU).filter (fun e => R e.1 e.2)
  let L := W.image (fun y => (o,y))
  let H := W.image (fun x => (x,o))
  have inc : A.offDiag.filter (fun e => R e.1 e.2)⊆(I∪L)∪H := by
    rintro ⟨x,y⟩ h
    obtain ⟨off,hit⟩ := Finset.mem_filter.mp h
    obtain ⟨xa,ya,ne⟩ := Finset.mem_offDiag.mp off
    rcases where_edge x xa y ya ne hit with inside|⟨rfl,wy⟩|⟨rfl,wx⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr inside,hit⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ wy))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ wx)
  have low := Finset.card_le_card inc
  have ui := Finset.card_union_le I L
  have uh := Finset.card_union_le (I∪L) H
  have ub : I.card≤2*U.card := internal U R rows
  have l : L.card≤W.card := Finset.card_image_le
  have h : H.card≤W.card := Finset.card_image_le
  have joined : U∪W⊆A := Finset.union_subset uA wA
  have size := Finset.card_le_card joined
  rw [Finset.card_union_of_disjoint apart] at size
  omega

#print axioms internal
#print axioms estimate

end Erdos132.CircleShellBudget
