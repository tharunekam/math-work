import CountingFrequencyCubePairs
import RegisteredFrequencyMargin

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical

/-- The density exponent after counting all 4^m-point configurations
remains inside an explicit double exponential in registered k. -/
theorem cube_frequency_exponent (k m : ℕ) (hm : m≤k) :
    freimanDensityExponent (2^(2*k+8)) m * 4^m ≤ 2^(15*k+22) := by
  have e := freiman_exponent_bound k m hm
  refine (Nat.mul_le_mul_right (4^m) e).trans ?_
  have p : 4^m=2^(2*m) := by rw [Nat.pow_mul]; rfl
  rw [p,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem registered_agreeing_frequency_cubes {k n M P : ℕ} (hk : 6≤k) (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬ cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ (ξ : (Fin (n+1) → ZMod (P+1)) → AddChar (ZMod (P+1)) ℂ)
        (B : Finset (Fin (n+1) → ZMod (P+1))),
      (∀ w∈B, (derivativeDelta k)^8/2 ≤ Complex.normSq
        (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w))) ∧
      IntrinsicFrequencyQuads (fun w => w∈B) (fun w => AddChar.zmodAddEquiv.symm (ξ w)) ∧
      frequencyReciprocal (2^(15*k+22)) ≤ cyclicConfigurationAverage (n+1) (fun r g h =>
        let X := cyclicFrequencyGrid (n+1) r g h
        let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
        if (∀ a b, X a b∈B) ∧
           (∀ u v, frequencyCubeAlternate (n+1) (fun z => F (X u z)) =
            frequencyCubeAlternate (n+1) (fun z => F (X v z))) then 1 else 0) := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  let b := freimanDensityExponent (2^(2*k+8)) (n+1)
  let τ := frequencyReciprocal b
  have τpos : 0 < τ := by dsimp [τ,frequencyReciprocal]; positivity
  have nc : n+1≤k := by
    have h : order k≤k := by unfold order; split_ifs <;> omega
    omega
  obtain ⟨ξ,B,size,laws,heavy⟩ := registered_multifreiman_frequency_domain hn χ prime failure
  have den : τ ≤ 𝔼 w : Fin (n+1) → ZMod (P+1), if w∈B then (1:ℝ) else 0 := by
    have ev : (𝔼 w : Fin (n+1) → ZMod (P+1), if w∈B then (1:ℝ) else 0) =
        (B.card:ℝ)/(Fintype.card (Fin (n+1) → ZMod (P+1)):ℝ) := by
      simp [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
    rw [ev]
    apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin (n+1) → ZMod (P+1))))).mpr
    exact (mul_le_mul_of_nonneg_right (trimmed_frequency_binary_floor (2^(2*k+8)) (n+1)) (Nat.cast_nonneg _)).trans size
  have keep := many_agreeing_frequency_cubes (n+1) (fun w => w∈B)
    (fun w => AddChar.zmodAddEquiv.symm (ξ w)) (frequency_lines_intrinsic ξ B laws) τpos.le den
  refine ⟨ξ,B,heavy,frequency_lines_intrinsic ξ B laws,le_trans ?_ keep⟩
  have nBound : b*4^(n+1) ≤ 2^(15*k+22) := cube_frequency_exponent k (n+1) nc
  have hp := inv_anti₀ (by positivity : 0 < (2:ℝ)^(b*4^(n+1)))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) nBound)
  simpa only [frequencyReciprocal,τ,pow_mul,inv_pow] using hp

end E138Regularity.Higher
