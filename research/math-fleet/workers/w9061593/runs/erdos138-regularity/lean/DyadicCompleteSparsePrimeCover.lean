import CompleteSparseFamilyPrimeCover

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- Uniform base case for the quantitative geometric induction, directly
in its binary density parameter. In all dimensions to be assembled, this
base loses at most 2^(-t)|I|p genuine pairs, needs log p ≥ 2^(36+7t),
and gives every surviving input a common partition of width at least
p^(1/2^(30+6t))/2. -/
theorem dyadic_complete_sparse_prime_cover {p t : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p)) (f : ∀ i, ZMod p → V i)
    (law : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (f i))
    (tp : 1 ≤ t) (count : Fintype.card I ≤ 2^t) (C : ℕ) (cp : 0 < C)
    (reserve : (4*C)^2 ≤ p) (room : (2:ℝ)^(36+7*t) ≤ Real.log (p:ℝ)) :
    let η := 1/(2:ℝ)^t
    (∑ i, if η ≤ density (A i) then 0 else ((A i).card : ℝ)) ≤
        (Fintype.card I : ℝ)*(η*(p:ℝ)) ∧
      ∃ (q K : ℕ) (len : Fin (p/K) → ℕ),
        0 < q ∧ (q : ZMod p) ≠ 0 ∧ 0 < K ∧ Real.exp (Real.log (p:ℝ)/((2:ℝ)^(30+6*t))) ≤ 2*(K:ℝ) ∧
        (∀ b, K ≤ len b ∧ C*(q*len b) ≤ p ∧ b.val*K+len b ≤ p) ∧
        Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
          (q : ZMod p)*((z.1.val*K+z.2.val : ℕ) : ZMod p)) ∧
        ∀ i, η ≤ density (A i) → ∃ slope : V i, ∀ b, ∃ c : V i, ∀ j : Fin (len b),
          let x := (q : ZMod p)*((b.val*K+j.val : ℕ) : ZMod p)
          x ∈ A i → f i x=c+j.val • slope := by
  intro η
  have two : 0 < (2:ℝ)^t := by positivity
  have eta : 0 < η := div_pos zero_lt_one two
  have four : (4:ℝ)^t=(2:ℝ)^t*(2:ℝ)^t := by rw [← mul_pow]; norm_num
  have power : 1 ≤ η*(4:ℝ)^t := by
    rw [four]
    calc
      1 ≤ (2:ℝ)^t := one_le_pow₀ (by norm_num)
      _ = η*((2:ℝ)^t*2^t) := by dsimp only [η]; field_simp <;> ring
  let T := uniformFreimanRank η t
  let R := max 1 ((Fintype.card I : ℝ)*(T:ℝ))
  let ρ := min 1 (η/(8*max 1 (T:ℝ)))
  obtain ⟨width, cost⟩ := dyadic_original_prime_threshold (η := η) (t := t) le_rfl count
  obtain ⟨loss, cover⟩ := complete_sparse_family_prime_cover A f law eta t tp power
  obtain ⟨q,K,len,qp,nz,kp,relative,shape,bij,rows⟩ := cover C cp reserve (cost.trans room)
  have positiveR : 0 < 64*R := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have plog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have transfer : Real.exp (Real.log (p:ℝ)/((2:ℝ)^(30+6*t))) ≤
      Real.exp (Real.log (p:ℝ)/(64*R)) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity) positiveR).mpr
    exact mul_le_mul_of_nonneg_left width plog
  exact ⟨loss,q,K,len,qp,nz,kp,transfer.trans relative,shape,bij,rows⟩

end E138Regularity.Higher
