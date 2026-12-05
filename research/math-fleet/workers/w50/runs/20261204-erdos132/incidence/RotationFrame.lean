import RotationDirections
import DirectionCardinality

namespace Erdos132.RotationFrame

open Erdos132.DiameterArc Erdos132.RotationDirections Erdos132.DirectionIncidence Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem eq_of_occupied_mem (F : Subfield ℂ) (A : Finset Plane)
    (H : ↥(occupiedDirections F A)) (x y : Plane) (hne : x ≠ y)
    (h : coord x - coord y ∈ H.val) : direction F x y = H.val := by
  obtain ⟨⟨a,b⟩,_,eq⟩ := mem_image.mp H.property
  change direction F a b = H.val at eq
  rw [←eq] at h ⊢
  exact (direction_eq_iff_mem F x y a b hne).mpr h

private noncomputable def pick (F : Subfield ℂ) (A : Finset Plane)
    (defaultDirection : ↥(occupiedDirections F A)) (x y : ↥A) : ↥(occupiedDirections F A) :=
  if h : x.val ≠ y.val then
    ⟨direction F x.val y.val, mem_image.mpr
      ⟨(x.val,y.val),mem_offDiag.mpr ⟨x.property,y.property,h⟩,rfl⟩⟩
  else defaultDirection

private noncomputable def frame (F : Subfield ℂ) (A : Finset Plane)
    (defaultDirection : ↥(occupiedDirections F A)) :
    Directions (↥A) (↥(occupiedDirections F A)) where
  line d x y := coord x.val - coord y.val ∈ d.val
  direction := pick F A defaultDirection
  refl := by intro d x; simp
  symm := by
    intro d x y h
    simpa only [neg_sub] using d.val.neg_mem h
  trans := by
    intro d x y z h₁ h₂
    simpa only [sub_add_sub_cancel] using d.val.add_mem h₁ h₂
  unique := by
    intro d e x y hxy hd he
    have hn : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    exact Subtype.ext ((eq_of_occupied_mem F A d x.val y.val hn hd).symm.trans
      (eq_of_occupied_mem F A e x.val y.val hn he))
  incident := by
    intro x y
    by_cases h : x.val = y.val
    · change coord x.val - coord y.val ∈ (pick F A defaultDirection x y).val
      rw [h,sub_self]
      exact Submodule.zero_mem _
    · change coord x.val - coord y.val ∈ (pick F A defaultDirection x y).val
      simp only [pick,dif_pos h]
      exact Submodule.mem_span_singleton_self _

theorem card_le_occupied_square (F : Subfield ℂ) (A : Finset Plane)
    (p q r : Plane) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hpq : p ≠ q)
    (outside : coord p - coord r ∉ direction F p q) :
    A.card ≤ ((occupiedDirections F A).card - 1)^2 := by
  classical
  let pp : ↥A := ⟨p,hp⟩
  let qq : ↥A := ⟨q,hq⟩
  let rr : ↥A := ⟨r,hr⟩
  let base : ↥(occupiedDirections F A) := ⟨direction F p q,mem_image.mpr
    ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,hpq⟩,rfl⟩⟩
  let I := frame F A base
  have unequal : pp ≠ qq := fun e => hpq (congrArg Subtype.val e)
  have off : ¬I.line (I.direction pp qq) pp rr := by
    change coord p - coord r ∉ (pick F A base pp qq).val
    simpa only [pick,pp,qq,dif_pos hpq] using outside
  simpa only [Fintype.card_coe] using I.card_le_directions pp qq rr unequal off

theorem card_le_rare_square (A : Finset Plane) (p q r : Plane) (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (hpq : p ≠ q)
    (outside : coord p - coord r ∉ direction (rotationField A) p q) :
    A.card ≤ ((rareDistances A).card - 1)^2 := by
  apply (card_le_occupied_square _ A p q r hp hq hr hpq outside).trans
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_right (card_rotation_directions_le_rare A) 1) 2

end Erdos132.RotationFrame

#print axioms Erdos132.RotationFrame.card_le_occupied_square
#print axioms Erdos132.RotationFrame.card_le_rare_square
