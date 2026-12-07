import ProjectiveChart

/-! Rescale the finite row covectors of a nonconcurrent row frame so that
the intercepts of a distinguished column are exactly (1,0) and (0,1).
The hypotheses only concern incidences and distinct projective marks. -/
namespace FourPointLines.UnitAxisChart

open Lean.Grind
open ProjectiveChart

universe u

theorem triple_ext {K : Type u} {p q : Triple K}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hz
  rfl

section Ring

variable {K : Type u} [CommRing K]

theorem scaled_evaluate (s : K) (line p : Triple K) :
    evaluate (scale s line) p = s*evaluate line p := by
  dsimp [evaluate, scale]
  grind

private theorem swap_zero (p q : Triple K) (h : cross p q = origin) : cross q p = origin := by
  have hx := congrArg Triple.x h
  have hy := congrArg Triple.y h
  have hz := congrArg Triple.z h
  dsimp [origin, cross] at hx hy hz
  apply triple_ext <;> dsimp [origin, cross] <;> grind

theorem cross_zero_swap (p q : Triple K) : cross p q = origin ↔ cross q p = origin :=
  ⟨swap_zero p q, swap_zero q p⟩

theorem scaled_frame (s t : K) (B A D : Triple K) :
    determinant (scale s B) (scale t A) D = (s*t)*determinant B A D := by
  dsimp [scale, determinant, evaluate, cross]
  grind

end Ring

section Field

variable {K : Type u} [Field K]

theorem product_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  apply hb
  have hi := Field.inv_mul_cancel ha
  calc
    b = (Inv.inv a * a)*b := by rw [hi, Semiring.one_mul]
    _ = Inv.inv a * (a*b) := Semiring.mul_assoc _ _ _
    _ = 0 := by rw [h, Semiring.mul_zero]

/-- Unit intercepts for the distinguished column C. Here B and A are the
vertical and horizontal axis covectors, and D is the chosen row at infinity. -/
theorem exists_unit_axis_chart (B A D C : Triple K)
    (frame : determinant B A D ≠ 0)
    (hBA : cross (cross B C) (cross A C) ≠ origin)
    (hDA : cross (cross D C) (cross A C) ≠ origin)
    (hDB : cross (cross D C) (cross B C) ≠ origin) :
    ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧ determinant (scale s B) (scale t A) D ≠ 0 ∧
      affinePair (coordinates (scale s B) (scale t A) D (cross A C)) = (1,0) ∧
      affinePair (coordinates (scale s B) (scale t A) D (cross B C)) = (0,1) := by
  let P := cross A C
  let Q := cross B C
  have hX : evaluate B P ≠ 0 := mark_off_other_row B A C hBA
  have hAB : cross (cross A C) (cross B C) ≠ origin :=
    fun h => hBA ((cross_zero_swap _ _).1 h)
  have hY : evaluate A Q ≠ 0 := mark_off_other_row A B C hAB
  have hZP : evaluate D P ≠ 0 := mark_off_other_row D A C hDA
  have hZQ : evaluate D Q ≠ 0 := mark_off_other_row D B C hDB
  have hAP : evaluate A P = 0 := (mark_incident A C).1
  have hBQ : evaluate B Q = 0 := (mark_incident B C).1
  let s := evaluate D P * Inv.inv (evaluate B P)
  let t := evaluate D Q * Inv.inv (evaluate A Q)
  have sx : s * evaluate B P = evaluate D P := by
    unfold s
    rw [Semiring.mul_assoc, Field.inv_mul_cancel hX, Semiring.mul_one]
  have ty : t * evaluate A Q = evaluate D Q := by
    unfold t
    rw [Semiring.mul_assoc, Field.inv_mul_cancel hY, Semiring.mul_one]
  have hs : s ≠ 0 := fun h => hZP (sx.symm.trans (by rw [h, Semiring.zero_mul]))
  have ht : t ≠ 0 := fun h => hZQ (ty.symm.trans (by rw [h, Semiring.zero_mul]))
  refine ⟨s,t,hs,ht,?_,?_,?_⟩
  · rw [scaled_frame]
    exact product_ne_zero (product_ne_zero hs ht) frame
  · change (Inv.inv (evaluate D P) * evaluate (scale s B) P,
      Inv.inv (evaluate D P) * evaluate (scale t A) P) = (1,0)
    simp only [scaled_evaluate, sx, hAP, Semiring.mul_zero, Field.inv_mul_cancel hZP]
  · change (Inv.inv (evaluate D Q) * evaluate (scale s B) Q,
      Inv.inv (evaluate D Q) * evaluate (scale t A) Q) = (0,1)
    simp only [scaled_evaluate, ty, hBQ, Semiring.mul_zero, Field.inv_mul_cancel hZQ]

end Field

#print axioms scaled_evaluate
#print axioms cross_zero_swap
#print axioms scaled_frame
#print axioms product_ne_zero
#print axioms exists_unit_axis_chart
end FourPointLines.UnitAxisChart
