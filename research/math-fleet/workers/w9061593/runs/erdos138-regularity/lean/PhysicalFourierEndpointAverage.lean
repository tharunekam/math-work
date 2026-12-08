import TensorProgressionDomination
import QuarticWindowLocalization
import OriginalSignedEndpointBox

namespace E138Regularity.Higher
open Finset Complex OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

/-- The absolute square of a normalized true Fourier integrand is the
normalized mixed product on two independent genuine physical endpoints. -/
theorem endpoint_square_pair {I:Type*} [Fintype I] (F:I→ℂ) :
    ((Complex.normSq (𝔼 j:I,F j):ℝ):ℂ) = 𝔼 a:I,𝔼 b:I,F a*conj (F b) := by
  have conjugate : conj (𝔼 j:I,F j)=𝔼 j:I,conj (F j) := by
    simp [Fintype.expect_eq_sum_div_card]
  rw [←Complex.mul_conj,conjugate,Fintype.expect_mul_expect]

/-- Every original frequency coordinate and both true height samples are
localized to the same ordinary window, after averaging the physical
translate. The loss is exactly four per frequency direction. -/
theorem localize_all_fourier_squares {p:ℕ} [Fact p.Prime] (n L:ℕ) (hL:0<L)
    (b:Fin n→ZMod p) (q:ZMod p) (A:(Fin n→ZMod p)→ZMod p→ℂ) :
    (𝔼 j:Fin n→Fin L,
      Complex.normSq (𝔼 x:ZMod p,A (fun i=>b i+q*((j i).val:ZMod p)) x)) ≤
    (4:ℝ)^n*(𝔼 w:Fin n→Fin (2*L)×Fin (2*L),𝔼 t:ZMod p,
      Complex.normSq (𝔼 u:Fin (2*L),
        A (fun i=>b i+q*(((w i).2.val:ZMod p)-((w i).1.val:ZMod p)))
          (t+q*(u.val:ZMod p)))) := by
  letI : NeZero (2*L):=⟨by omega⟩
  let V (h:Fin n→ZMod p):=Complex.normSq (𝔼 x:ZMod p,A h x)
  have start:=all_direction_endpoint_domination n L hL b q V
    (fun h=>Complex.normSq_nonneg _)
  apply start.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.expect_le_expect
  intro w _
  exact translated_window_second_moment
    (A (fun i=>b i+q*(((w i).2.val:ZMod p)-((w i).1.val:ZMod p))))
    (fun u:Fin (2*L)=>q*(u.val:ZMod p))

/-- The right side is the actual real part of the two sampled Fourier
integrands. This is exactly the quantity whose integrand is reconstructed
as a signed endpoint box by genuine_fourier_signed_box. -/
theorem true_window_square_expansion {p n L:ℕ} [Fact p.Prime]
    (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ)
    (μ:(Fin n→ZMod p)→ZMod p) (h:Fin n→ZMod p) (t q:ZMod p) :
    Complex.normSq (𝔼 u:Fin (2*L),frequencyIntegrand f (μ h) χ h (t+q*(u.val:ZMod p))) =
      (𝔼 a:Fin (2*L),𝔼 b:Fin (2*L),
        frequencyIntegrand f (μ h) χ h (t+q*(a.val:ZMod p))*
          conj (frequencyIntegrand f (μ h) χ h (t+q*(b.val:ZMod p)))).re := by
  exact congrArg Complex.re (endpoint_square_pair
    (fun u:Fin (2*L)=>frequencyIntegrand f (μ h) χ h (t+q*(u.val:ZMod p))))

end E138Regularity.Higher
