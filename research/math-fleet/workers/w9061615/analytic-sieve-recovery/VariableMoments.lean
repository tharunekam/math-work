import FifthMoments

/-! Bound the second and higher even moments for the variable-band sieve. -/

namespace Fleet687.Bonferroni

open Finset Nat

private theorem fractional_local_second (P : Finset ℕ)
    (small : ∀ p ∈ P,(p:ℝ)⁻¹ ≤ 1/1000) :
    let v := fun p : ℕ => (p:ℝ)⁻¹
    let S := ∑ p ∈ P,v p
    1-S+S^2/2-S/2000 ≤ blockTrunc P v 2 := by
  let v := fun p : ℕ => (p:ℝ)⁻¹
  let S := ∑ p ∈ P,v p
  have squares : (∑ p ∈ P,(v p)^2) ≤ S/1000 := by
    dsimp only [S]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply sum_le_sum
    intro p hp
    have lower : 0≤v p := by dsimp only [v]; positivity
    have upper : v p≤1/1000 := small p hp
    nlinarith only [mul_nonneg lower (sub_nonneg.mpr upper)]
  rw [(trunc_one_two_exact P v).2]
  change 1-S+S^2/2-S/2000 ≤ 1-S+(S^2-∑ p ∈ P,(v p)^2)/2
  linarith only [squares]

theorem variable_second (P : Finset ℕ) {s : ℝ}
    (mass : (∑ p ∈ P,(p:ℝ)⁻¹) ≤ s) (short : s≤1)
    (small : ∀ p ∈ P,(p:ℝ)⁻¹ ≤ 1/1000) :
    1-s+s^2/2-s/2000 ≤ blockTrunc P (fun p:ℕ => (p:ℝ)⁻¹) 2 := by
  let S := ∑ p ∈ P,(p:ℝ)⁻¹
  have leS : S≤s := mass
  have factor : 0≤1+1/2000-(S+s)/2 := by linarith only [leS,short]
  have second := fractional_local_second P small
  change 1-S+S^2/2-S/2000 ≤ _ at second
  nlinarith only [second,mul_nonneg (sub_nonneg.mpr leS) factor]

theorem variable_even (P : Finset ℕ) (k : ℕ) {s : ℝ}
    (mass : (∑ p ∈ P,(p:ℝ)⁻¹) ≤ s)
    (small : ∀ p ∈ P,(p:ℝ)⁻¹ ≤ 1/1000) :
    1-s+s^2/2-s/2000-s^3/6 ≤ blockTrunc P (fun p:ℕ => (p:ℝ)⁻¹) (2*k) := by
  let v := fun p : ℕ => (p:ℝ)⁻¹
  let S := ∑ p ∈ P,v p
  have leS : S≤s := mass
  have v0 (p : ℕ) : 0≤v p := by dsimp only [v]; positivity
  have unit (p : ℕ) (_ : p∈P) : 0≤v p ∧ v p≤1 := reciprocal_unit_interval p
  have three : 6*(blockTrunc P v 2-blockTrunc P v 3) ≤ S^3 := by
    rw [block_trunc_gap (k:=1)]
    simpa [Nat.factorial] using factorial_rankMass P v v0 3
  have order : blockTrunc P v 3 ≤ blockTrunc P v (2*k) :=
    (block_trunc_envelopes P v unit 1).1.trans (block_trunc_envelopes P v unit k).2
  have second := fractional_local_second P small
  change 1-S+S^2/2-S/2000 ≤ blockTrunc P v 2 at second
  have factor : 0≤1+1/2000-(S+s)/2+(S^2+S*s+s^2)/6 := by
    nlinarith only [sq_nonneg (S-1),sq_nonneg (s-1),sq_nonneg (S+s-2)]
  nlinarith only [second,three,order,mul_nonneg (sub_nonneg.mpr leS) factor]

theorem variable_rank_loss (P : Finset ℕ) (k : ℕ) {s u : ℝ}
    (mass : (∑ p ∈ P,(p:ℝ)⁻¹) ≤ s) (positive : 0<u)
    (den : u≤blockTrunc P (fun p:ℕ => (p:ℝ)⁻¹) (2*k)) :
    let v := fun p:ℕ => (p:ℝ)⁻¹
    (blockTrunc P v (2*k)-blockTrunc P v (2*k+1))/blockTrunc P v (2*k) ≤
      s^(2*k+1)/(((2*k+1).factorial:ℝ)*u) := by
  let v := fun p:ℕ => (p:ℝ)⁻¹
  let S := ∑ p ∈ P,v p
  let g := blockTrunc P v (2*k)-blockTrunc P v (2*k+1)
  have nonneg (p : ℕ) : 0≤v p := by dsimp only [v]; positivity
  have S0 : 0≤S := sum_nonneg (fun p _ => nonneg p)
  have sr : 0≤s := S0.trans mass
  have fact : 0 < ((2*k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have a : ((2*k+1).factorial:ℝ)*g ≤ S^(2*k+1) := by
    dsimp only [g]
    rw [block_trunc_gap]
    exact factorial_rankMass P v nonneg _
  have b := a.trans (pow_le_pow_left₀ S0 mass (2*k+1))
  have coefficient : 0≤s^(2*k+1)/(((2*k+1).factorial:ℝ)*u) := by positivity
  apply (div_le_iff₀ (positive.trans_le den)).mpr
  calc
    g ≤ s^(2*k+1)/((2*k+1).factorial:ℝ) := (le_div_iff₀ fact).mpr (by linarith only [b])
    _ = (s^(2*k+1)/(((2*k+1).factorial:ℝ)*u))*u := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left den coefficient

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.variable_second
#print axioms Fleet687.Bonferroni.variable_even
#print axioms Fleet687.Bonferroni.variable_rank_loss
