import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.HeptagonAxis
open ComplexConjugate

variable {K : Type*} [Field K] [CharZero K]

/-- Algebraic squared spoke value when the old vertices are unit phases.
    Physically x and y are the two conjugate coordinates of the new point. -/
def spoke (x y a : K) : K := 1+x*y-x/a-y*a

theorem equal_spokes_axis {x y a b : K} (ha : a≠0) (hb : b≠0) (different : a≠b)
    (same : spoke x y a=spoke x y b) : x=y*a*b := by
  have h : (a-b)*(x-y*a*b)=0 := by
    unfold spoke at same
    field_simp [ha,hb] at same
    linear_combination same
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr different))

theorem spoke_norm (p a : ℂ) (unit : Complex.normSq a=1) :
    spoke p (conj p) a = (Complex.normSq (p-a) : ℂ) := by
  have product : a*conj a=1 := by simpa [unit] using Complex.mul_conj a
  have nz : a≠0 := by intro zero; simp [zero] at product
  have inv : conj a=a⁻¹ := by
    apply mul_left_cancel₀ nz
    exact product.trans (mul_inv_cancel₀ nz).symm
  rw [← Complex.mul_conj,map_sub,inv]
  unfold spoke
  field_simp [nz] <;> ring

end Erdos132.HeptagonAxis
#print axioms Erdos132.HeptagonAxis.equal_spokes_axis
#print axioms Erdos132.HeptagonAxis.spoke_norm
