import Mathlib

namespace TableauFleet

/-- A fine entry stays close to the lift of its distinct coarse label. -/
def InBand (spacing radius rank value : ℤ) : Prop :=
  spacing * rank - radius ≤ value ∧ value ≤ spacing * rank + radius

theorem inBand_add (spacing radius rank value shift step : ℤ)
    (h : InBand spacing radius rank value) (hs : -step ≤ shift ∧ shift ≤ step) :
    InBand spacing (radius + step) rank (value + shift) := by
  unfold InBand at *
  omega

theorem inBand_strict_order {spacing radius a b x y : ℤ}
    (hgap : 2 * radius < spacing) (hD : 0 ≤ radius)
    (ha : InBand spacing radius a x) (hb : InBand spacing radius b y)
    (hab : a < b) : x < y := by
  have hm := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega)
    (show 0 ≤ spacing by omega)
  rw [mul_add, mul_one] at hm
  unfold InBand at ha hb
  omega

/-- The comparison of distinct entries is unchanged even after independent fine adjustments.
The extra unit permits the tie-breaking offset in the bounded jeu-de-taquin rule. -/
theorem inBand_compare {spacing radius a b x y : ℤ}
    (hgap : 2 * radius + 1 < spacing) (hD : 0 ≤ radius)
    (ha : InBand spacing radius a x) (hb : InBand spacing radius b y)
    (hne : a ≠ b) :
    (x < y ↔ a < b) ∧ (x ≤ y ↔ a < b) ∧ (x + 1 < y ↔ a < b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hm := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega)
      (show 0 ≤ spacing by omega)
    rw [mul_add, mul_one] at hm
    unfold InBand at ha hb
    omega
  · have hm := mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega)
      (show 0 ≤ spacing by omega)
    rw [mul_add, mul_one] at hm
    unfold InBand at ha hb
    omega

/-- Descend an invertible fine map through stable coordinate bands with specified lifts.
Only the finitely many lifted configurations and their round trips need stability. -/
def coarseSlideEquiv {A B X Y : Type*} (e : X ≃ Y)
    (liftA : A → X) (decodeA : X → A) (liftB : B → Y) (decodeB : Y → B)
    (leftLift : ∀ a, decodeA (liftA a) = a) (rightLift : ∀ b, decodeB (liftB b) = b)
    (leftStable : ∀ a, decodeA (e.symm (liftB (decodeB (e (liftA a))))) =
      decodeA (e.symm (e (liftA a))))
    (rightStable : ∀ b, decodeB (e (liftA (decodeA (e.symm (liftB b))))) =
      decodeB (e (e.symm (liftB b)))) : A ≃ B where
  toFun a := decodeB (e (liftA a))
  invFun b := decodeA (e.symm (liftB b))
  left_inv a := by
    change decodeA (e.symm (liftB (decodeB (e (liftA a))))) = a
    rw [leftStable, e.symm_apply_apply, leftLift]
  right_inv b := by
    change decodeB (e (liftA (decodeA (e.symm (liftB b))))) = b
    rw [rightStable, e.apply_symm_apply, rightLift]

end TableauFleet
