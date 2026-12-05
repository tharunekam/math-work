import W34SignedTransform

/-! # Arithmetic of order-four character sums for signed B3 packings -/

open scoped ComplexConjugate

namespace W34OrderFourArithmetic

theorem no_pell_minus_fifteen (x y : ℤ) : x^2-8*y^2 ≠ -15 := by
  intro h
  have hn : ∀ a b : ZMod 9, a^2-8*b^2 ≠ -15 := by decide
  apply hn (x : ZMod 9) (y : ZMod 9)
  exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 9)) h

theorem no_gaussian_coordinates {m u v k : ℤ} (hk : k ≠ 0) (hn : u ≠ 0 ∨ v ≠ 0)
    (hm : k^2 = m-2)
    (hu : (u^2+v^2-(2*m-2)+k)*u=0)
    (hv : (u^2+v^2-(2*m-2)-k)*v=0) : False := by
  rcases hn with h | h
  · have h₁ := (mul_eq_zero.mp hu).resolve_right h
    have hv0 : v=0 := by
      by_contra h'
      have h₂ := (mul_eq_zero.mp hv).resolve_right h'
      exact hk (by linarith)
    subst v
    apply no_pell_minus_fifteen (4*k-1) u
    nlinarith
  · have h₂ := (mul_eq_zero.mp hv).resolve_right h
    have hu0 : u=0 := by
      by_contra h'
      have h₁ := (mul_eq_zero.mp hu).resolve_right h'
      exact hk (by linarith)
    subst u
    apply no_pell_minus_fifteen (4*k+1) v
    nlinarith

theorem fourth_root_cases {z : ℂ} (hz : z^4=1) :
    z=1 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I := by
  have he : (z-1)*(z+1)*(z-Complex.I)*(z+Complex.I)=0 := by
    calc
      _ = (z^2-1)*(z^2-Complex.I^2) := by ring
      _ = 0 := by rw [Complex.I_sq]; linear_combination hz
  rcases mul_eq_zero.mp he with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))

end W34OrderFourArithmetic
