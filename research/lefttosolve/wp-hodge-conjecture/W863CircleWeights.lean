import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! A single unit scalar distinguishes all the exponents from zero through D.
In particular every off-diagonal character in degree D acts nontrivially. -/

namespace W863CircleWeights

theorem exists_distinguishing_unit (D : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ a b : ℕ, a ≤ D → b ≤ D → a ≠ b → z^a * (star z)^b ≠ 1 := by
  let M := D + 1
  have hM : M ≠ 0 := Nat.succ_ne_zero D
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have primitive : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hM
  have unit : ‖z‖ = 1 :=
    congrArg (fun u : NNReal => (u : ℝ)) (primitive.nnnorm_eq_one hM)
  have cancel : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [Complex.conj_mul', unit, Complex.ofReal_one, one_pow]
  refine ⟨z, unit, fun a b ha hb unequal eqn => ?_⟩
  have powers := congrArg (fun w : ℂ => w * z^b) eqn
  change (z^a * (star z)^b) * z^b = 1 * z^b at powers
  rw [mul_assoc, ← mul_pow, cancel, one_pow, mul_one, one_mul] at powers
  exact unequal (primitive.pow_inj (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb) powers)

theorem exists_nontrivial (a b : ℕ) (h : a ≠ b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^a * (star z)^b ≠ 1 := by
  obtain ⟨z, unit, detect⟩ := exists_distinguishing_unit (a+b)
  exact ⟨z, unit, detect a b (by omega) (by omega) h⟩

/-- A value fixed by a nontrivial scalar character is zero. -/
theorem fixed_zero {a b : ℕ} (unequal : a ≠ b) (w : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (z^a * (star z)^b) * w = w) : w = 0 := by
  obtain ⟨z, unit, nontrivial⟩ := exists_nontrivial a b unequal
  have eqn : (z^a * (star z)^b - 1) * w = 0 := by rw [sub_mul, h z unit, one_mul, sub_self]
  exact (mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr nontrivial)

end W863CircleWeights
