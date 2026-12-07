import AbelShell
import BlockShifted

/-! Exact order-two Bonferroni sums on large canonical prime blocks. -/

namespace Fleet687.Bonferroni

open Finset

private theorem low_trunc_insert {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (p : ι) (outside : p ∉ P) (v : ι → ℝ) (r : ℕ) :
    blockTrunc (insert p P) v (r+1) =
      blockTrunc P v (r+1) - v p * blockTrunc P v r := by
  unfold blockTrunc
  rw [sum_powerset_insert outside, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro T member
  have fresh : p ∉ T := fun h => outside (mem_powerset.mp member h)
  rw [card_insert_of_notMem fresh, prod_insert fresh]
  by_cases small : T.card ≤ r
  · rw [if_pos small, if_pos (Nat.succ_le_succ small)]
  · rw [if_neg small, if_neg (fun h => small (Nat.le_of_succ_le_succ h)), mul_zero]

theorem trunc_one_two_exact {ι : Type*} (P : Finset ι) (v : ι → ℝ) :
    blockTrunc P v 1 = 1 - ∑ i ∈ P, v i ∧
    blockTrunc P v 2 = 1 - (∑ i ∈ P, v i) +
      ((∑ i ∈ P, v i)^2 - ∑ i ∈ P, (v i)^2)/2 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [blockTrunc]
  | @insert p P outside ih =>
    have zero : blockTrunc P v 0 = 1 := by simp [blockTrunc]
    rw [low_trunc_insert P p outside v 0, low_trunc_insert P p outside v 1,
      ih.1, ih.2, zero, sum_insert outside, sum_insert outside]
    constructor <;> ring

theorem trunc_two_lower_of_mass {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (mass : ∑ i ∈ P, v i ≤ 49/50) (small : ∀ i ∈ P, 0 ≤ v i ∧ v i ≤ 1/100) :
    99/200 ≤ blockTrunc P v 2 := by
  apply large_shell_upper_two mass _ (trunc_one_two_exact P v).2
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact sum_le_sum fun i hi => by
    nlinarith [mul_nonneg (small i hi).1 (sub_nonneg.mpr (small i hi).2)]

theorem scale_block_small_mass (x r : ℕ) (large : 7 ≤ r) :
    (∑ p ∈ scaleBlock x r, (p:ℝ)⁻¹) ≤ 49/50 ∧
    ∀ p ∈ scaleBlock x r, 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1/100 := by
  have big : 128 ≤ 2^r := (by decide : 128 ≤ 2^7).trans
    (Nat.pow_le_pow_right (by decide) large)
  have pair : blockScale (r+1) = (blockScale r)^2 := by
    unfold blockScale
    rw [pow_succ (2:ℕ) r, pow_mul]
  have sub : scaleBlock x r ⊆ (Finset.Ioc (blockScale r) ((blockScale r)^2)).filter Nat.Prime := by
    intro p hp
    obtain ⟨prime, lo, hi, _⟩ := mem_scaleBlock.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo, pair ▸ hi⟩, prime⟩
  constructor
  · exact (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => by positivity).trans
      (reciprocal_large_dyadic_shell (2^r) big)
  · intro p hp
    have hundred : 100 ≤ blockScale r := (by decide : 100 ≤ 2^7).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 7 ≤ 2^r))
    have limit : (100:ℝ) ≤ p := by
      exact_mod_cast hundred.trans (mem_scaleBlock.mp hp).2.1.le
    refine ⟨by positivity, ?_⟩
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) limit

theorem large_block_cubic_loss (x r : ℕ) (large : 7 ≤ r) :
    let P := scaleBlock x r
    let v := fun p : ℕ => (p:ℝ)⁻¹
    99/200 ≤ blockTrunc P v 2 ∧
    (blockTrunc P v 2 - blockTrunc P v 3) / blockTrunc P v 2 ≤
      ((49:ℝ)/50)^3/(6*(99/200)) := by
  let P := scaleBlock x r
  let v := fun p : ℕ => (p:ℝ)⁻¹
  have data := scale_block_small_mass x r large
  have upper := trunc_two_lower_of_mass P v data.1 data.2
  refine ⟨upper, ?_⟩
  apply large_shell_rank_two_error
    (sum_nonneg (fun p (_ : p ∈ P) => (by positivity : 0 ≤ (p:ℝ)⁻¹))) data.1 _ upper
  have moment := factorial_rankMass P v (fun p => by dsimp [v]; positivity) 3
  have diff : blockTrunc P v 2 - blockTrunc P v 3 = rankMass P v 3 := block_trunc_gap P v 1
  rw [diff]
  norm_num [Nat.factorial] at moment
  linarith

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.trunc_one_two_exact
#print axioms Fleet687.Bonferroni.trunc_two_lower_of_mass
#print axioms Fleet687.Bonferroni.scale_block_small_mass
#print axioms Fleet687.Bonferroni.large_block_cubic_loss
