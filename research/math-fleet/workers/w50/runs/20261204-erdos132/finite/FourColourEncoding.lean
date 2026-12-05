module
public import PlanarGram
public import Mathlib.Data.Fintype.EquivFin
public section

namespace Erdos132.FourColourEncoding

open Finset Erdos132.PlanarGram
open scoped Classical

/-- Extend the set of realized squared lengths to a palette of size four.
The resulting labels are injective even when fewer than four lengths occur. -/
theorem encode {n : Nat} (A : Finset Plane) (p : Fin n ≃ A)
    (few : (A.offDiag.image (fun t => dist t.1 t.2)).card ≤ 4) :
    ∃ (c : Fin n → Fin n → Fin 4) (x : Fin 4 → ℝ), Function.Injective x ∧
      ∀ i j, i < j → sqDist (p i).val (p j).val = x (c i j) := by
  classical
  let distances := A.offDiag.image (fun t => dist t.1 t.2)
  let squares := distances.image (fun d : ℝ => d^2)
  have small : squares.card ≤ 4 := card_image_le.trans few
  obtain ⟨palette, includes, size⟩ := Infinite.exists_superset_card_eq squares 4 small
  let q : Fin 4 ≃ palette := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  have inject : Function.Injective (fun i => (p i).val) := Subtype.val_injective.comp p.injective
  have present (i j : Fin n) (h : i ≠ j) : sqDist (p i).val (p j).val ∈ palette := by
    apply includes
    apply mem_image.mpr
    refine ⟨dist (p i).val (p j).val, ?_, rfl⟩
    exact mem_image.mpr ⟨((p i).val, (p j).val), mem_offDiag.mpr
      ⟨(p i).property, (p j).property, inject.ne h⟩, rfl⟩
  let c (i j : Fin n) : Fin 4 := if h : i ≠ j then
    q.symm ⟨sqDist (p i).val (p j).val, present i j h⟩ else 0
  refine ⟨c, fun r => (q r).val, Subtype.val_injective.comp q.injective, ?_⟩
  intro i j h
  simp only [c, dif_pos h.ne, Equiv.apply_symm_apply]

end Erdos132.FourColourEncoding

#print axioms Erdos132.FourColourEncoding.encode
