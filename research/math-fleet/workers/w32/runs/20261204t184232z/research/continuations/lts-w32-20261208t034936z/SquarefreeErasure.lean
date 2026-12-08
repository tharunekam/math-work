import Mathlib

namespace Fleet661

-- Research-only cancellation algebra.
theorem orientation_squarefree_cancel_crossmultiply {F : Type*} [Field F]
    (u wp da db gamma ii : F) (ha : da ≠ 0) (hb : db ≠ 0)
    (hg : gamma ≠ 0) :
    u*wp/(gamma*da) = ii/db ↔ u*wp*db = ii*gamma*da := by
  have h : gamma*da ≠ 0 := mul_ne_zero hg ha
  simpa only [mul_assoc] using
    (div_eq_div_iff h hb :
      u*wp/(gamma*da) = ii/db ↔ (u*wp)*db = ii*(gamma*da))

theorem orientation_cancel_scale_unique {F : Type*} [Field F]
    (u v r s : F) (hr : r ≠ 0) (hu : u*r=s) (hv : v*r=s) : u=v := by
  have h : (u-v)*r=0 := by rw [sub_mul, hu, hv, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hr)

theorem orientation_cancel_candidate_unique {F : Type*} [Field F]
    (x y c s : F) (hc : c ≠ 0) (hx : x*c=s) (hy : y*c=s) : x=y := by
  exact orientation_cancel_scale_unique x y c s hc hx hy

theorem orientation_erasure_palette_algebra (m n K C : ℝ) (hm : 0<m)
    (h : m*(n-2*K) ≤ C) : (n-C/m)/2 ≤ K := by
  have h' : n-2*K ≤ C/m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using h)
  linarith

end Fleet661
