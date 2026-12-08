import HigherDerivative
import HigherDerivativeScale
import CubicRunEstimate

namespace E138Regularity.Higher

open Finset E138Regularity E138Regularity.Cubic OMA.AP4Counting OMA.E138Regularity
open scoped BigOperators

private theorem normalized (p n : ℕ) [NeZero p]
    (F : ZMod p → (Fin n → ZMod p) → ℝ) :
    (𝔼 x, 𝔼 h, F x h) = ((p:ℝ)^(n+1))⁻¹ * ∑ x, ∑ h, F x h := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,div_eq_mul_inv,← Finset.sum_mul,pow_succ,mul_inv_rev]
  ring

/-- Every remaining nonuniform registered cube has quantitatively many
lower derivatives that correlate with local quadratic phases. Both the
correlation and the lengths are explicit functions of k and P. -/
theorem registered_derivative_orbits {k n M P : ℕ} (hk : 6 ≤ k) (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime) (hM : 0 < M) (inside : 2*M < P+1)
    (res : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    let δ := derivativeDelta k
    let cost := (2:ℝ)^220*Real.log (3/δ)^12
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ S : Finset (Fin n → ZMod (P+1)), δ^8*(Fintype.card (Fin n → ZMod (P+1)):ℝ) ≤ (S.card:ℝ) ∧
      ∀ t ∈ S, ∃ (L : ℕ) (q : ZMod (P+1)) (A B : ZMod (P+1) → ℝ),
        q ≠ 0 ∧ Real.exp (Real.log ((P+1:ℕ):ℝ)/cost) ≤ (L:ℝ) ∧ L ≤ P+1 ∧
        ((P+1:ℕ):ℝ)*(L:ℝ)*Real.exp (-cost) ≤
          ∑ a : ZMod (P+1), ‖∑ j ∈ range L, (multiDerivative f t (a+j • q):ℂ)*quadraticPhase (A a) (B a) j‖ := by
  classical
  intro δ cost f
  let : Fact ((P+1).Prime) := ⟨prime⟩
  have hs : n+3 ≤ k := by
    rw [← hn]
    unfold order
    split_ifs <;> omega
  have delta := derivative_delta_bounds k
  have size := registered_prime_pays (p:=((P+1:ℕ):ℝ)) (k:=k) (by exact_mod_cast hM : (1:ℝ) ≤ M)
    (by exact_mod_cast (show M ≤ P+1 by omega)) res
  apply many_quadratic_orbits f (fun x => balanced_one_bound χ M x.val) delta.1
    (delta.2.trans (by norm_num)) size
  let F (x : ZMod (P+1)) (h : Fin (n+3) → ZMod (P+1)) :=
    ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)
  have transport : (∑ x, ∑ h, F x h) = cyclicMass (n+3) P M χ :=
    OrderTwo.cube_vertex_transport (P:=P) (s:=n+3) f
  have raw := le_of_not_gt failure
  rw [hn] at raw
  let powP : ℝ := ((P+1:ℕ):ℝ)^(n+3+1)
  have pp : 0 < powP := by dsimp [powP]; positivity
  change 2*δ^8 ≤ 𝔼 x, 𝔼 h, F x h
  rw [normalized,transport]
  change 2*δ^8 ≤ powP⁻¹*cyclicMass (n+3) P M χ
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ pp).mpr
  calc (2*δ^8)*powP ≤ tolerance k^(2^(n+3))*powP :=
         mul_le_mul_of_nonneg_right (derivative_fits_failure hs) pp.le
       _ = powP*tolerance k^(2^(n+3)) := mul_comm _ _
       _ ≤ _ := raw

end E138Regularity.Higher
