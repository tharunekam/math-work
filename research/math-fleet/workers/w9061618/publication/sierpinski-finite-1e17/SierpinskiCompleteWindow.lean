import SierpinskiFiniteStock

namespace SierpinskiCompleteWindow

open SierpinskiBitmapRange17

/-- A weighted-divisor certificate together with its three strictly ordered Egyptian
denominators. The equality is the denominator-cleared form of 5/p = 1/x+1/y+1/z. -/
def Ordered (p : ℕ) : Prop :=
  ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
    p<5*x ∧ 5*x≤3*p ∧ u∣x ∧ w∣x ∧ (5*x-p)∣u+p*w

/-- The original weighted family argument needs only p > 56121610. Exactly 202
indices of the base progression can lie below that threshold. -/
private theorem small_screen :
    (List.range 202).all (fun k => decide (k=0) ||
      !(SierpinskiFiniteRange17.passes (headMasks++tailMasks) (278460*k+1))) = true := by
  decide +kernel

theorem ordered_for_nonunit {p : ℕ} (nonunit : 1<p) (upper : p≤bound)
    (base : p%278460=1)
    (masks : SierpinskiFiniteRange17.passes (headMasks++tailMasks) p = true) :
    Ordered p := by
  have lower : 56121610<p := by
    by_contra! below
    have index : p/278460<202 := by omega
    have divided : 278460*(p/278460)+1=p := by omega
    have hit := List.all_eq_true.mp small_screen (p/278460) (List.mem_range.mpr index)
    rw [divided,masks] at hit
    simp at hit
    omega
  exact ordered_window lower upper base masks

/-- The exceptional unit cannot satisfy the required inequalities for the first denominator. -/
theorem ordered_iff_nonunit {p : ℕ} (upper : p≤bound) (base : p%278460=1)
    (masks : SierpinskiFiniteRange17.passes (headMasks++tailMasks) p = true) :
    Ordered p ↔ p≠1 := by
  constructor
  · rintro ⟨x, y, z, u, w, hx, hxy, hyz, frac, lo, hi, hu, hw, div⟩ unit
    omega
  · intro unit
    exact ordered_for_nonunit (by omega) upper base masks

end SierpinskiCompleteWindow
#print axioms SierpinskiCompleteWindow.ordered_for_nonunit
#print axioms SierpinskiCompleteWindow.ordered_iff_nonunit
