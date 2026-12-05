import PatternMultiplicity
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.PaletteEncoding
open Finset Erdos132.PlanarGram Erdos132.PatternRestriction
open scoped Classical

/-- Any point set with at most k distinct distances admits a k-colour
description with injective squared-length labels. Unused colours may
be assigned arbitrary distinct labels. -/
theorem exists_encoding (A : Finset Plane) {n k : ℕ} (cardA : A.card=n) (hk : 0<k)
    (few : (A.offDiag.image (fun t => dist t.1 t.2)).card≤k) :
    ∃ (p : Fin n ≃ A) (x : Fin k → ℝ) (c : Colouring n k), Function.Injective x ∧
      (∀ i j, i<j → sqDist (p i).val (p j).val = x (c i j)) ∧
      (∀ d ∈ A.offDiag.image (fun t => dist t.1 t.2), ∃ r, d^2 = x r) := by
  classical
  let D := A.offDiag.image (fun t => dist t.1 t.2)
  let S := D.image (fun d : ℝ => d^2)
  have cs : S.card≤k := card_image_le.trans few
  obtain ⟨T,sub,count⟩ := Infinite.exists_superset_card_eq S k cs
  let e : T ≃ Fin k := Finset.equivFinOfCardEq count
  let p : Fin n ≃ A := (Finset.equivFinOfCardEq cardA).symm
  let x (i : Fin k) : ℝ := (e.symm i).val
  have pinj : Function.Injective (fun i => (p i).val) := Subtype.val_injective.comp p.injective
  have memT (i j : Fin n) (ne : i≠j) : sqDist (p i).val (p j).val ∈ T := by
    apply sub
    apply mem_image_of_mem
    exact mem_image.mpr ⟨((p i).val,(p j).val),mem_offDiag.mpr
      ⟨(p i).property,(p j).property,pinj.ne ne⟩,rfl⟩
  let c (i j : Fin n) : Fin k := if h : i≠j then e ⟨_,memT i j h⟩ else ⟨0,hk⟩
  refine ⟨p,x,c,Subtype.val_injective.comp e.symm.injective,?_,?_⟩
  · intro i j h
    simp only [c,dif_pos h.ne,x,Equiv.symm_apply_apply]
  · intro d hd
    have t : d^2∈T := sub (mem_image_of_mem (fun v : ℝ => v^2) hd)
    refine ⟨e ⟨_,t⟩,?_⟩
    simp only [x,Equiv.symm_apply_apply]

end Erdos132.PaletteEncoding

#print axioms Erdos132.PaletteEncoding.exists_encoding
