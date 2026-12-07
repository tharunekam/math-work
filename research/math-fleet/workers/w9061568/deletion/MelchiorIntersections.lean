import Init.Grind.Tactics
import Init.Grind.Ring.Field

/-! In the affine chart the column with intercepts (a,0), (0,b) has
equation b x + a y = ab. The line through (j,0) parallel to a column
with intercepts (e,0), (0,f) has equation f x + e y = fj. -/
namespace MelchiorIntersections
open Lean Grind

def onColumn [CommRing K] (a b x y : K) : Prop := b*x + a*y = a*b

def onParallel [CommRing K] (e f j x y : K) : Prop := f*x + e*y = f*j

private theorem cancel_nonzero_left [Field K] (a b : K) (ha : a ≠ 0)
    (h : a*b = 0) : b = 0 := by
  have hi := Field.inv_mul_cancel ha
  have hh := congrArg (fun z : K => a⁻¹*z) h
  grind

theorem intersection_unique [Field K] (a b e f j x y X Y : K)
    (transverse : b*e-a*f ≠ 0) (hc : onColumn a b x y)
    (hp : onParallel e f j x y) (hC : onColumn a b X Y)
    (hP : onParallel e f j X Y) : X = x ∧ Y = y := by
  unfold onColumn at hc hC
  unfold onParallel at hp hP
  have hd₁ : b*(X-x)+a*(Y-y) = 0 := by grind
  have hd₂ : f*(X-x)+e*(Y-y) = 0 := by grind
  have hx : (b*e-a*f)*(X-x) = 0 := by
    have he := congrArg (fun z : K => e*z) hd₁
    have ha := congrArg (fun z : K => a*z) hd₂
    grind
  have hy : (b*e-a*f)*(Y-y) = 0 := by
    have hb := congrArg (fun z : K => b*z) hd₂
    have hf := congrArg (fun z : K => f*z) hd₁
    grind
  have dx := cancel_nonzero_left _ _ transverse hx
  have dy := cancel_nonzero_left _ _ transverse hy
  grind

theorem transport_intersection [Field K] (q r a b e f j x y X Y : K)
    (inverse : q*r = 1) (transverse : b*e-a*f ≠ 0)
    (hc : onColumn a b x y) (hp : onParallel e f j x y)
    (hC : onColumn (q*a) (r*b) X Y)
    (hP : onParallel (q*e) (r*f) (q*j) X Y) : X = q*x ∧ Y = r*y := by
  have h₁ : onColumn (q*a) (r*b) (q*x) (r*y) := by
    unfold onColumn at hc ⊢
    have h := congrArg (fun z : K => (q*r)*z) hc
    grind
  have h₂ : onParallel (q*e) (r*f) (q*j) (q*x) (r*y) := by
    unfold onParallel at hp ⊢
    have h := congrArg (fun z : K => (q*r)*z) hp
    grind
  have det : (r*b)*(q*e) - (q*a)*(r*f) = b*e-a*f := by grind
  exact intersection_unique _ _ _ _ _ _ _ _ _ (by rw [det]; exact transverse) h₁ h₂ hC hP

end MelchiorIntersections
