import FiniteFourierCubeSeed
import OriginalRealOrderDrop

open Finset
open scoped BigOperators ComplexConjugate
open OMA.FiniteFourierCubes

namespace E138Regularity.RealOrderDrop

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- In any 2-divisible additive group the trivial multiplicative character is the only
self-inverse character. This applies to every odd prime field. -/
theorem different_inverse_of_nontrivial (doubles : Function.Surjective fun x : G => x + x)
    {χ : AddChar G ℂ} (nontrivial : χ ≠ 1) : χ ≠ χ⁻¹ := by
  intro same
  have square : χ * χ = 1 := calc
    _ = χ * χ⁻¹ := congrArg (fun γ : AddChar G ℂ => χ * γ) same
    _ = _ := by simp
  apply nontrivial
  ext y
  obtain ⟨x, rfl⟩ := doubles y
  change χ (x + x) = 1
  rw [χ.map_add_eq_mul]
  exact DFunLike.congr_fun square x

/-- An actual real row has conjugate Fourier coefficients at opposite frequencies. -/
theorem opposite_real_coefficients (g : G → ℝ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => (g x : ℂ)) χ⁻¹ =
      conj (fourierCoeff (fun x => (g x : ℂ)) χ) := by
  unfold fourierCoeff
  rw [complex_conj_expect]
  apply Finset.expect_congr rfl
  intro x _
  rw [AddChar.inv_apply, AddChar.map_neg_eq_conj, map_mul]
  simp

/-- Pointwise all-frequency fourth moment, including the sharp half-Parseval bound
at every nonzero true character. The only hypothesis on the group is surjective doubling. -/
theorem genuine_quadratic_order_drop (doubles : Function.Surjective fun x : G => x + x)
    (g : G → ℝ) :
    2 * quadraticEnergy g ≤ (𝔼 x : G, (g x)^2)^2 + (𝔼 x : G, g x)^4 := by
  classical
  let m (χ : AddChar G ℂ) := Complex.normSq (fourierCoeff (fun x => (g x : ℂ)) χ)
  let v : ℝ := 𝔼 x : G, (g x)^2
  let S : Finset (AddChar G ℂ) := Finset.univ.erase 1
  have pos (χ : AddChar G ℂ) : 0 ≤ m χ := Complex.normSq_nonneg _
  have parseval : ∑ χ, m χ = v := by
    dsimp [m, v]
    rw [fourier_parseval]
    simp only [Complex.normSq_ofReal, pow_two]
  have unit : fourierCoeff (fun x => (g x : ℂ)) 1 = ((𝔼 x : G, g x : ℝ) : ℂ) := by
    rw [fourierCoeff, Complex.ofReal_expect]
    simp
  have zeroMass : m 1 = (𝔼 x : G, g x)^2 := by
    simp only [m, unit, Complex.normSq_ofReal, pow_two]
  have split (a : AddChar G ℂ → ℝ) : (∑ χ ∈ S, a χ) + a 1 = ∑ χ, a χ :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have mass : ∑ χ ∈ S, m χ = v - m 1 := by linarith only [split m, parseval]
  have trivialBound : m 1 ≤ v := by
    have nonnegative : 0 ≤ ∑ χ ∈ S, m χ := Finset.sum_nonneg fun χ _ => pos χ
    linarith only [nonnegative, mass]
  have each (χ : AddChar G ℂ) (mem : χ ∈ S) : m χ ≤ (1 / 2 : ℝ) * v := by
    have notOne := (Finset.mem_erase.mp mem).1
    have equal : m χ = m χ⁻¹ := by
      dsimp [m]
      rw [opposite_real_coefficients, Complex.normSq_conj]
    have pair := opposite_atoms_half (different_inverse_of_nontrivial doubles notOne) m pos equal
    linarith only [pair, parseval]
  have estimate := fourth_moment_from_atom_bound S m (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (pos 1) trivialBound (fun χ _ => pos χ) each mass
  rw [quadraticEnergy_eq_fourier]
  change 2 * (∑ χ, (m χ)^2) ≤ v^2 + (𝔼 x : G, g x)^4
  rw [← split (fun χ => (m χ)^2)]
  rw [zeroMass] at estimate ⊢
  linarith only [estimate]

/-- Every point in an odd prime field is a double. -/
theorem odd_prime_doubling {p : ℕ} [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0) :
    Function.Surjective fun x : ZMod p => x + x := by
  intro y
  exact ⟨y / 2, by rw [← two_mul, mul_comm, div_mul_cancel₀ _ odd]⟩

/-- Every original cube degree on the odd prime field, with both lower-order terms
written as measurable moments of the actual original derivative sections. -/
theorem genuine_all_degree_section_drop {p : ℕ} [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0)
    (n : ℕ) (f : ZMod p → ℝ) :
    2 * (𝔼 x : ZMod p, 𝔼 h : Fin (n+2) → ZMod p,
        ∏ w : Fin (n+2) → Bool, f (x + ∑ j, if w j then h j else 0)) ≤
      𝔼 t : Fin n → ZMod p,
        (𝔼 x : ZMod p, (multiDerivative f t x)^2)^2 +
          (𝔼 x : ZMod p, multiDerivative f t x)^4 := by
  rw [cube_as_mean_quadratic, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro t _
  exact genuine_quadratic_order_drop (odd_prime_doubling odd) (multiDerivative f t)

end E138Regularity.RealOrderDrop
