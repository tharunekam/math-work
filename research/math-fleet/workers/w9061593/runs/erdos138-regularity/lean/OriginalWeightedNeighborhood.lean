import Mathlib

open scoped BigOperators
open Finset

namespace E138Regularity.OriginalWeightedNeighborhood

variable {K : Type*} [Fintype K] [AddCommGroup K]

noncomputable def interaction (f g R : K → ℝ) : ℝ :=
  ∑ i : K, ∑ x : K, f i * g x * R (i+x)

noncomputable def normalizedPairSums (p : ℝ) (μ : K → ℝ) (s : K) : ℝ :=
  (∑ i : K, μ i * μ (s-i)) / p

theorem pair_sums_total (p : ℝ) (μ : K → ℝ) :
    (∑ s : K, normalizedPairSums p μ s) = (∑ i : K, μ i)^2/p := by
  classical
  have reindex (i : K) : (∑ s : K, μ (s-i)) = ∑ s : K, μ s :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
  unfold normalizedPairSums
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, reindex]
  rw [← sum_mul,pow_two]

theorem pair_sums_probability_cap (p : ℝ) (pp : 0 < p) (μ : K → ℝ)
    (pos : ∀ i, 0 ≤ μ i) (cap : ∀ i, μ i ≤ 1) (total : (∑ i : K, μ i) ≤ p) :
    (∀ s, 0 ≤ normalizedPairSums p μ s ∧ normalizedPairSums p μ s ≤ 1) ∧
      (∑ s, normalizedPairSums p μ s) ≤ p := by
  have massPos : 0 ≤ ∑ i : K, μ i := sum_nonneg (fun i _ => pos i)
  constructor
  · intro s
    refine ⟨div_nonneg (sum_nonneg (fun i _ => mul_nonneg (pos i) (pos _))) pp.le,?_⟩
    apply (div_le_iff₀ pp).mpr
    rw [one_mul]
    apply le_trans _ total
    apply sum_le_sum
    intro i _
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (cap (s-i)) (pos i))
  · rw [pair_sums_total,div_le_iff₀ pp,pow_two]
    exact mul_le_mul total total massPos pp.le

private theorem constant_interactions (μ R : K → ℝ) (u : ℝ) :
    interaction (fun _ => u) μ R = u*(∑ x, μ x)*(∑ i, R i) ∧
      interaction μ (fun _ => u) R = u*(∑ x, μ x)*(∑ i, R i) := by
  have right (x : K) : (∑ i : K, R (i+x)) = ∑ i : K, R i :=
    Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
  have left (i : K) : (∑ x : K, R (i+x)) = ∑ x : K, R x :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  constructor
  · unfold interaction
    rw [sum_comm]
    simp_rw [← mul_sum,right]
    rw [← sum_mul,← mul_sum]
  · unfold interaction
    simp_rw [← mul_sum,left]
    rw [← sum_mul,← sum_mul,mul_comm (∑ x, μ x) u]

/-- A positive original four-mark energy produces a weighted bipartite
neighborhood using genuinely large left atoms and observable squared right
atoms. The ambient normalization p counts physical inputs alone. -/
theorem physical_weighted_neighborhood {p e u : ℝ} (pp : 0 ≤ p) (up : 0 ≤ u)
    (μ R : K → ℝ) (np : ∀ i, 0 ≤ μ i) (nr : ∀ s, 0 ≤ R s)
    (muMass : (∑ i, μ i) ≤ p) (sumMass : (∑ s, R s) ≤ p)
    (energy : e*p^2 ≤ interaction μ μ R) :
    let L (i : K) := if u ≤ μ i then μ i else 0
    u*(e-2*u)*p^2 ≤ interaction L (fun x => (μ x)^2) R := by
  classical
  intro L
  have lifted (i : K) : 0 ≤ L i := by dsimp only [L]; split_ifs <;> first | exact np i | norm_num
  have atom (i x : K) : μ i*μ x ≤ L i*L x+u*μ x+μ i*u := by
    by_cases hi : u ≤ μ i
    · by_cases hx : u ≤ μ x
      · have a := mul_nonneg up (np x)
        have b := mul_nonneg (np i) up
        simp only [L,if_pos hi,if_pos hx]
        linarith
      · simpa only [L,if_pos hi,if_neg hx,mul_zero,zero_add] using
          (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (np i)).trans
            (le_add_of_nonneg_left (mul_nonneg up (np x)))
    · have cut := mul_le_mul_of_nonneg_right (le_of_not_ge hi) (np x)
      have rest := mul_nonneg (np i) up
      simp only [L,if_neg hi,zero_mul,zero_add]
      linarith
  have addBudget : interaction μ μ R ≤ interaction L L R+
      interaction (fun _ => u) μ R+interaction μ (fun _ => u) R := by
    unfold interaction
    simp only [←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun x _ => by
      simpa only [add_mul] using mul_le_mul_of_nonneg_right (atom i x) (nr _)
  have mass : u*(∑ x, μ x)*(∑ i, R i) ≤ u*p^2 := by
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul muMass sumMass (sum_nonneg (fun i _ => nr i)) pp) up
  obtain ⟨left,right⟩ := constant_interactions μ R u
  rw [left,right] at addBudget
  have kept : (e-2*u)*p^2 ≤ interaction L L R := by linarith
  have liftRight (x : K) : u*L x ≤ (μ x)^2 := by
    by_cases hx : u ≤ μ x
    · simpa only [L,if_pos hx,pow_two] using mul_le_mul_of_nonneg_right hx (np x)
    · simp only [L,if_neg hx,mul_zero,sq_nonneg]
  calc
    _ = u*((e-2*u)*p^2) := by ring
    _ ≤ u*interaction L L R := mul_le_mul_of_nonneg_left kept up
    _ ≤ _ := by
      unfold interaction
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro x _
      calc
        _ = L i*(u*L x)*R (i+x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (liftRight x) (lifted i)) (nr _)

/-- The fixed 4096-probe argument uses exactly this polynomial input. -/
theorem visible_neighborhood_from_original_energy {p e : ℝ} (pp : 0 < p) (ep : 0 ≤ e)
    (μ : K → ℝ) (np : ∀ i, 0 ≤ μ i) (cap : ∀ i, μ i ≤ 1)
    (mass : (∑ i, μ i) ≤ p) (energy : e*p^2 ≤ interaction μ μ (normalizedPairSums p μ)) :
    let u := e/16
    let L (i : K) := if u ≤ μ i then μ i else 0
    (e^2/32)*p^2 ≤ interaction L (fun x => (μ x)^2) (normalizedPairSums p μ) := by
  intro u L
  obtain ⟨range,total⟩ := pair_sums_probability_cap p pp μ np cap mass
  apply le_trans _ (physical_weighted_neighborhood pp.le (show 0 ≤ u by positivity) μ
    (normalizedPairSums p μ) np (fun i => (range i).1) mass total energy)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg p)
  dsimp only [u]
  nlinarith [sq_nonneg e]

end E138Regularity.OriginalWeightedNeighborhood
