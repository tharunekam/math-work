import GenuineGraphFourierPairing
import OriginalNetworkElimination

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

/-- Simultaneous generator selection at arbitrarily many original physical
contexts. Each observable already has nonnegative vertical spectrum, so only
one copy per generator is needed. The common weight may have arbitrary support. -/
theorem genuine_selected_graph_fourth_moment {G Z J : Type*} [Fintype G] [AddCommGroup G]
    [Fintype Z] [AddCommGroup Z] [Fintype J]
    (H : J → G → Z → ℂ) (ξ : J → G → AddChar Z ℂ) (θ : G → ℝ) (amp : J → G → ℝ)
    (transverse : ∀ j t, physicalFourierAlgebra (fun h => H j h t) ≤ 1)
    (exactAmp : ∀ j h, fourierCoeff (H j h) (ξ j h)=(amp j h:ℂ))
    {γ : ℝ} (gp : 0 ≤ γ) (weight : ∀ h, 0 ≤ θ h) (visible : ∀ h, θ h ≠ 0 → ∀ j, γ ≤ amp j h) :
    (γ^(Fintype.card J)*(𝔼 h : G, θ h))^4 ≤
      𝔼 t : J → Z, ∑ χ : AddChar G ℂ,
        ‖fourierCoeff (fun h => (θ h:ℂ)*(∏ j : J, conj (ξ j h (t j)))) χ‖^4 := by
  classical
  let f (t : J → Z) (h : G) := ∏ j : J, H j h (t j)
  let g (t : J → Z) (h : G) := (θ h:ℂ)*(∏ j : J, conj (ξ j h (t j)))
  let total : ℝ := 𝔼 h : G, θ h*(∏ j, amp j h)
  have cap (t : J → Z) : physicalFourierAlgebra (f t) ≤ 1 :=
    original_fourier_algebra_finprod univ (fun j h => H j h (t j)) (fun j _ => transverse j (t j))
  have eval (h : G) : (𝔼 t : J → Z, f t h*g t h)=(θ h:ℂ)*(∏ j, (amp j h:ℂ)) := by
    have point (t : J → Z) : f t h*g t h=(θ h:ℂ)*(∏ j, conj (ξ j h (t j))*H j h (t j)) := by
      simp only [f,g,prod_mul_distrib]
      ring
    simp_rw [point]
    rw [←mul_expect,mean_independent_original_summands (fun j y => conj (ξ j h y)*H j h y)]
    apply congrArg (fun c : ℂ => (θ h:ℂ)*c)
    exact prod_congr rfl (fun j _ => exactAmp j h)
  have mean : (𝔼 t : J → Z, 𝔼 h : G, f t h*g t h)=(total:ℂ) := by
    rw [expect_comm]
    simp only [eval,total,Complex.ofReal_expect,Complex.ofReal_mul,Complex.ofReal_prod]
  have ep : 0 ≤ γ^Fintype.card J*(𝔼 h : G, θ h) := mul_nonneg (pow_nonneg gp _) (expect_nonneg (fun h _ => weight h))
  have mass : γ^Fintype.card J*(𝔼 h : G, θ h) ≤ total := by
    rw [mul_expect]
    apply expect_le_expect
    intro h _
    by_cases hz : θ h=0
    · simp [hz]
    · have lower : γ^Fintype.card J ≤ ∏ j, amp j h := by
        simpa using prod_le_prod (s:=univ) (fun (_ : J) _ => gp) (fun j _ => visible h hz j)
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left lower (weight h)
  have absmean : ‖𝔼 t : J → Z, 𝔼 h : G, f t h*g t h‖=total := by
    rw [mean,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ep.trans mass)]
  have high := transverse_family_fourth_moment f g cap
  rw [absmean] at high
  exact (pow_le_pow_left₀ ep mass 4).trans high

end E138Regularity.PhysicalProbeSampling
