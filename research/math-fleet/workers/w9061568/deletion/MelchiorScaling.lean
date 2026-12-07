import Init.Grind.Tactics
import Init.Grind.Ring.Field

/-! The three affine points are (x,y), (qx,y/q), and (q²x,y/q²).
Giving the last two ordinates by multiplication equations keeps the determinant
identity valid in every commutative ring, independently of a division operation. -/
namespace MelchiorScaling
open Lean Grind

def affineDet [CommRing K] (x₀ y₀ x₁ y₁ x₂ y₂ : K) : K :=
  (x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀)

theorem scaling_determinant [CommRing K] (q x y v w : K)
    (hv : q * v = y) (hw : q ^ 2 * w = y) :
    q ^ 2 * affineDet x y (q*x) v (q^2*x) w =
      x*y*(q-1)^3*(q+1) := by
  unfold affineDet
  grind

theorem scaling_noncollinear [CommRing K]
    (nonzeroProduct : ∀ a b : K, a ≠ 0 → b ≠ 0 → a*b ≠ 0)
    (q x y v w : K) (hv : q*v = y) (hw : q^2*w = y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hq : q^2 ≠ 1) :
    affineDet x y (q*x) v (q^2*x) w ≠ 0 := by
  have hminus : q - 1 ≠ 0 := by intro h; apply hq; grind
  have hplus : q + 1 ≠ 0 := by intro h; apply hq; grind
  have hcub : (q - 1)^3 ≠ 0 := by
    have cube : (q-1)^3 = ((q-1)*(q-1))*(q-1) := by grind
    rw [cube]
    exact nonzeroProduct _ _ (nonzeroProduct _ _ hminus hminus) hminus
  have hprod := nonzeroProduct _ _ (nonzeroProduct _ _ (nonzeroProduct _ _ hx hy) hcub) hplus
  intro h
  have det := scaling_determinant q x y v w hv hw
  rw [h] at det
  apply hprod
  grind

private theorem field_product_ne_zero [Field K] (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  have hi := Field.inv_mul_cancel ha
  have hh := congrArg (fun z : K => a⁻¹*z) h
  apply hb
  grind

theorem orbit_noncollinear [Field K] (q x y : K)
    (hq0 : q ≠ 0) (hq : q^2 ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    affineDet x y (q*x) (y/q) (q^2*x) ((y/q)/q) ≠ 0 := by
  have h₁ := Field.div_mul_cancel (x := y) hq0
  have h₂ := Field.div_mul_cancel (x := y/q) hq0
  apply scaling_noncollinear field_product_ne_zero q x y (y/q) ((y/q)/q)
  · grind
  · grind
  · exact hx
  · exact hy
  · exact hq

end MelchiorScaling
