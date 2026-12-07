import SixthShell
import NinthMoments

namespace Fleet687.Bonferroni

open Finset

theorem sixth_scale_mass (x r : ℕ) (large : 7 ≤ r) :
    (∑ p ∈ scaleBlock x r,(p:ℝ)⁻¹) ≤ 5/6 := by
  have big : 128 ≤ 2^r := (by decide : 128≤2^7).trans (Nat.pow_le_pow_right (by decide) large)
  have square : blockScale (r+1)=(blockScale r)^2 := by
    unfold blockScale
    rw [pow_succ (2:ℕ) r,pow_mul]
  have subset : scaleBlock x r ⊆ (Ioc (blockScale r) ((blockScale r)^2)).filter Nat.Prime := by
    intro p hp
    obtain ⟨prime,lo,hi,_⟩ := mem_scaleBlock.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,square ▸ hi⟩,prime⟩
  exact (sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => by positivity)).trans (sixth_square_mass _ big)

theorem sixth_low_moments (x r : ℕ) (large : 7 ≤ r) :
    let P := scaleBlock x r
    let v := fun p:ℕ => (p:ℝ)⁻¹
    (1/2 ≤ blockTrunc P v 2 ∧
      (blockTrunc P v 2 - blockTrunc P v 3)/blockTrunc P v 2 ≤ ((5:ℝ)/6)^3/3) ∧
    (1/3 ≤ blockTrunc P v 4 ∧
      (blockTrunc P v 4 - blockTrunc P v 5)/blockTrunc P v 4 ≤ ((5:ℝ)/6)^5/40) := by
  let P := scaleBlock x r
  let v := fun p : ℕ => (p:ℝ)⁻¹
  let S := ∑ p ∈ P,v p
  have data := scale_block_small_mass x r large
  have nonneg (p : ℕ) : 0≤v p := by dsimp [v]; positivity
  have mass : S≤5/6 := sixth_scale_mass x r large
  have s0 : 0≤S := sum_nonneg (fun p _ => nonneg p)
  have scale : (∑ p ∈ P,(v p)^2) ≤ S/100 := by
    dsimp only [S]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply sum_le_sum
    intro p hp
    have hi := (data.2 p hp).2
    exact (by nlinarith only [mul_nonneg (nonneg p) (sub_nonneg.mpr hi)] :
      (v p)^2 ≤ v p*(100:ℝ)⁻¹)
  have two : 1/2 ≤ blockTrunc P v 2 := by
    rw [(trunc_one_two_exact P v).2]
    change 1/2 ≤ 1-S+(S^2-∑ p ∈ P,(v p)^2)/2
    nlinarith only [scale,mass,sq_nonneg (S-5/6)]
  have gap (k : ℕ) : (((2*k+1).factorial:ℕ):ℝ)*
      (blockTrunc P v (2*k)-blockTrunc P v (2*k+1)) ≤ S^(2*k+1) := by
    rw [block_trunc_gap]
    exact factorial_rankMass P v nonneg _
  have three := gap 1
  have five := gap 2
  norm_num [Nat.factorial] at three five
  have power3 := pow_le_pow_left₀ s0 mass 3
  have power5 := pow_le_pow_left₀ s0 mass 5
  have unit (p : ℕ) (_ : p∈P) : 0≤v p ∧ v p≤1 := reciprocal_unit_interval p
  have lower := (block_trunc_envelopes P v unit 1).1
  have upper := (block_trunc_envelopes P v unit 2).2
  have four : 1/3 ≤ blockTrunc P v 4 := by linarith only [two,three,power3,lower.trans upper]
  constructor
  · refine ⟨two,(div_le_iff₀ (by linarith only [two])).mpr ?_⟩
    linarith only [three,power3,two]
  · refine ⟨four,(div_le_iff₀ (by linarith only [four])).mpr ?_⟩
    linarith only [five,power5,four]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_scale_mass
#print axioms Fleet687.Bonferroni.sixth_low_moments
