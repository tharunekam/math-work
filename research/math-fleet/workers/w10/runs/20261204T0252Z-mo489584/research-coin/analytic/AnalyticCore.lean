import Mathlib

namespace OMA.CoinAnalytic489584

/-- Evaluate a finite Laplace sum directly on its cumulative count. The upper
endpoint term is retained, so the formula also applies to a moving cutoff. -/
def weightedPrefix (r : ℝ) (T : ℕ) (B : ℕ → ℝ) : ℝ :=
  (1 - r) * (∑ n ∈ Finset.range T, B n * r ^ n) + B T * r ^ T

theorem weightedPrefix_succ (r : ℝ) (T : ℕ) (B : ℕ → ℝ) :
    weightedPrefix r (T + 1) B =
      weightedPrefix r T B + (B (T + 1) - B T) * r ^ (T + 1) := by
  simp only [weightedPrefix, Finset.sum_range_succ, pow_succ]
  ring

/-- In particular, taking B to be the counts of ordered words of total at
most n recovers their weighted count up to T on the right. -/
theorem weightedPrefix_eq_count_increments (r : ℝ) (T : ℕ) (B : ℕ → ℝ) :
    weightedPrefix r T B =
      B 0 + ∑ n ∈ Finset.range T, (B (n + 1) - B n) * r ^ (n + 1) := by
  induction T with
  | zero => simp [weightedPrefix]
  | succ T ih =>
    rw [weightedPrefix_succ, ih, Finset.sum_range_succ]
    ring

theorem weightedPrefix_affine (r a b : ℝ) (T : ℕ) :
    weightedPrefix r T (fun n => a + b * (n : ℝ)) =
      a + b * ∑ n ∈ Finset.range T, r ^ (n + 1) := by
  induction T with
  | zero => simp [weightedPrefix]
  | succ T ih =>
    rw [weightedPrefix_succ, ih, Finset.sum_range_succ]
    simp only [Nat.cast_succ]
    ring

theorem weightedPrefix_mono {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (T : ℕ) {B D : ℕ → ℝ} (h : ∀ n ≤ T, B n ≤ D n) :
    weightedPrefix r T B ≤ weightedPrefix r T D := by
  unfold weightedPrefix
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₁)
    apply Finset.sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (h n (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (pow_nonneg h₀ n)
  · exact mul_le_mul_of_nonneg_right (h T le_rfl) (pow_nonneg h₀ T)

/-- A cumulative error C + ε n incurs at most C plus ε times the elementary
geometric sum. This estimate has no dependence on the cutoff. -/
theorem weightedPrefix_error {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (T : ℕ) (B : ℕ → ℝ) (c C ε : ℝ)
    (hB : ∀ n ≤ T, |B n - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) :
    |weightedPrefix r T B - c * ∑ n ∈ Finset.range T, r ^ (n + 1)| ≤
      C + ε * ∑ n ∈ Finset.range T, r ^ (n + 1) := by
  have hl := weightedPrefix_mono h₀ h₁ T
    (B := fun n => -C + (c - ε) * (n : ℝ)) (D := B) (by
      intro n hn
      nlinarith only [(abs_le.mp (hB n hn)).1])
  have hu := weightedPrefix_mono h₀ h₁ T
    (B := B) (D := fun n => C + (c + ε) * (n : ℝ)) (by
      intro n hn
      nlinarith only [(abs_le.mp (hB n hn)).2])
  rw [weightedPrefix_affine] at hl hu
  apply abs_le.mpr
  constructor <;> nlinarith only [hl, hu]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.weightedPrefix_succ
#print axioms OMA.CoinAnalytic489584.weightedPrefix_eq_count_increments
#print axioms OMA.CoinAnalytic489584.weightedPrefix_affine
#print axioms OMA.CoinAnalytic489584.weightedPrefix_mono
#print axioms OMA.CoinAnalytic489584.weightedPrefix_error
-- Append after FiniteLaplace.lean to compile the cumulative word-count bridge.
namespace OMA.CoinAnalytic489584

theorem weightedPrefix_point (r : ℝ) (v T : ℕ) :
    weightedPrefix r T (fun n => if v ≤ n then 1 else 0) =
      if v ≤ T then r ^ v else 0 := by
  induction T with
  | zero =>
    by_cases hz : v = 0
    · subst v
      simp [weightedPrefix]
    · simp [weightedPrefix, hz]
  | succ T ih =>
    rw [weightedPrefix_succ, ih]
    by_cases h : v ≤ T
    · simp [h, Nat.le_succ_of_le h]
    · by_cases h' : v ≤ T + 1
      · have hv : v = T + 1 := by omega
        subst v
        simp
      · simp [h, h']

theorem weightedPrefix_finset_sum {ι : Type*} (r : ℝ) (T : ℕ) (A : Finset ι)
    (B : ι → ℕ → ℝ) :
    weightedPrefix r T (fun n => ∑ i ∈ A, B i n) =
      ∑ i ∈ A, weightedPrefix r T (B i) := by
  classical
  calc
    _ = (1-r) * (∑ n ∈ Finset.range T, ∑ i ∈ A, B i n * r ^ n) +
          ∑ i ∈ A, B i T * r ^ T := by simp only [weightedPrefix, Finset.sum_mul]
    _ = (1-r) * (∑ i ∈ A, ∑ n ∈ Finset.range T, B i n * r ^ n) +
          ∑ i ∈ A, B i T * r ^ T := by rw [Finset.sum_comm (s := Finset.range T) (t := A)]
    _ = _ := by simp only [weightedPrefix, Finset.mul_sum, Finset.sum_add_distrib]

/-- The prefix counts may count any concrete finite set of words, with no
choice of order or bijection between words and represented values. -/
theorem weightedPrefix_count_finset {ι : Type*} (r : ℝ) (T : ℕ)
    (A : Finset ι) (v : ι → ℕ) :
    weightedPrefix r T (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) =
      ∑ i ∈ A.filter (fun i => v i ≤ T), r ^ v i := by
  classical
  have hcount : (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) =
      (fun n => ∑ i ∈ A, if v i ≤ n then (1 : ℝ) else 0) := by
    funext n
    rw [← Finset.sum_filter]
    simp
  rw [hcount, weightedPrefix_finset_sum]
  simp only [weightedPrefix_point, Finset.sum_filter]

theorem ordered_word_weight_sum (r : ℝ) (A : Finset ℕ) (H : ℕ) :
    (∑ s ∈ A, r ^ s) ^ H =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin H => A), r ^ (∑ i, w i) := by
  classical
  have hprod (w : Fin H → ℕ) (I : Finset (Fin H)) :
      (∏ i ∈ I, r ^ w i) = r ^ (∑ i ∈ I, w i) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih => simp [hi, ih, pow_add]
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro w _
  exact hprod w Finset.univ

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.weightedPrefix_point
#print axioms OMA.CoinAnalytic489584.weightedPrefix_finset_sum
#print axioms OMA.CoinAnalytic489584.weightedPrefix_count_finset
#print axioms OMA.CoinAnalytic489584.ordered_word_weight_sum
-- Append after FiniteLaplace.lean and HistogramSuffix.lean.
namespace OMA.CoinAnalytic489584

noncomputable def denomPrefix (D : Set ℕ) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (T+1)).filter (· ∈ D)

noncomputable def orderedPrefix (D : Set ℕ) (H T : ℕ) : Finset (Fin H → ℕ) :=
  (Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ T)

theorem mem_denomPrefix {D : Set ℕ} {T s : ℕ} :
    s ∈ denomPrefix D T ↔ s ∈ D ∧ s ≤ T := by
  classical
  simp [denomPrefix, and_comm]

theorem mem_orderedPrefix {D : Set ℕ} {H T : ℕ} {w : Fin H → ℕ} :
    w ∈ orderedPrefix D H T ↔ (∀ i, w i ∈ D) ∧ ∑ i, w i ≤ T := by
  classical
  constructor
  · intro hw
    obtain ⟨hp, htotal⟩ := Finset.mem_filter.mp hw
    refine ⟨fun i => (mem_denomPrefix.mp (Fintype.mem_piFinset.mp hp i)).1, htotal⟩
  · rintro ⟨hp, ht⟩
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr ⟨hp i, ?_⟩), ht⟩
    exact le_trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht

private theorem fixed_window_filter (D : Set ℕ) (H : ℕ) {n T : ℕ} (hn : n ≤ T) :
    ((Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ n)) =
      orderedPrefix D H n := by
  classical
  ext w
  rw [Finset.mem_filter, Fintype.mem_piFinset, mem_orderedPrefix]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨fun i => (mem_denomPrefix.mp (h i)).1, ht⟩
  · rintro ⟨h, ht⟩
    refine ⟨fun i => mem_denomPrefix.mpr ⟨h i, ?_⟩, ht⟩
    exact (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (ht.trans hn)

theorem weighted_orderedPrefix (D : Set ℕ) (H T : ℕ) (r : ℝ) :
    weightedPrefix r T (fun n => ((orderedPrefix D H n).card : ℝ)) =
      ∑ w ∈ orderedPrefix D H T, r ^ (∑ i, w i) := by
  classical
  let A := Fintype.piFinset (fun _ : Fin H => denomPrefix D T)
  let v (w : Fin H → ℕ) := ∑ i, w i
  have h (n : ℕ) (hn : n ≤ T) : A.filter (fun w => v w ≤ n) = orderedPrefix D H n :=
    fixed_window_filter D H hn
  have hs : (∑ n ∈ Finset.range T, ((orderedPrefix D H n).card : ℝ) * r ^ n) =
      ∑ n ∈ Finset.range T, ((A.filter (fun i => v i ≤ n)).card : ℝ) * r ^ n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [h n (Finset.mem_range.mp hn).le]
  calc
    _ = weightedPrefix r T (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) := by
      simp only [weightedPrefix, hs, h T le_rfl]
    _ = ∑ w ∈ A.filter (fun i => v i ≤ T), r^(v w) := weightedPrefix_count_finset r T A v
    _ = _ := by rw [h T le_rfl]

/-- A finite Laplace transform of the single denominations is bounded by the
word transforms at total cutoffs T and H*T, with repetitions allowed. -/
theorem word_laplace_sandwich (D : Set ℕ) (H T : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    weightedPrefix r T (fun n => ((orderedPrefix D H n).card : ℝ)) ≤
      (∑ s ∈ denomPrefix D T, r ^ s) ^ H ∧
    (∑ s ∈ denomPrefix D T, r ^ s) ^ H ≤
      weightedPrefix r (H*T) (fun n => ((orderedPrefix D H n).card : ℝ)) := by
  classical
  rw [ordered_word_weight_sum, weighted_orderedPrefix, weighted_orderedPrefix]
  constructor
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro w _ _
      exact pow_nonneg hr _
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      have hi := Fintype.mem_piFinset.mp hw
      apply mem_orderedPrefix.mpr
      refine ⟨fun i => (mem_denomPrefix.mp (hi i)).1, ?_⟩
      calc
        ∑ i, w i ≤ ∑ _i : Fin H, T := Finset.sum_le_sum (fun i _ => (mem_denomPrefix.mp (hi i)).2)
        _ = H * T := by simp
    · intro w _ _
      exact pow_nonneg hr _

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_denomPrefix
#print axioms OMA.CoinAnalytic489584.mem_orderedPrefix
#print axioms OMA.CoinAnalytic489584.weighted_orderedPrefix
#print axioms OMA.CoinAnalytic489584.word_laplace_sandwich
-- Append to FiniteLaplace.lean.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- A convergent geometric normalization transfers the asymptotic slope of the
cumulative word count to its finite weighted count, with arbitrary cutoffs. -/
theorem tendsto_weightedPrefix_of_affine_error
    (B : ℕ → ℝ) (c : ℝ)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |B n - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    (a r : ℕ → ℝ) (T : ℕ → ℕ) (L : ℝ)
    (ha₀ : ∀ N, 0 ≤ a N) (hr₀ : ∀ N, 0 ≤ r N) (hr₁ : ∀ N, r N ≤ 1)
    (ha : Tendsto a atTop (𝓝 0))
    (hG : Tendsto (fun N => a N * ∑ n ∈ Finset.range (T N), r N ^ (n + 1))
      atTop (𝓝 L)) :
    Tendsto (fun N => a N * weightedPrefix (r N) (T N) B) atTop (𝓝 (c * L)) := by
  let G (N : ℕ) : ℝ := ∑ n ∈ Finset.range (T N), r N ^ (n + 1)
  change Tendsto (fun N => a N * G N) atTop (𝓝 L) at hG
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := (ε / 4) / (|L| + 1)
  have hL : 0 < |L| + 1 := by positivity
  have hδ : 0 < δ := div_pos (by linarith) hL
  have hδL : δ * (|L| + 1) = ε / 4 := div_mul_cancel₀ _ hL.ne'
  obtain ⟨C, hC⟩ := hB δ hδ
  have hsmall : Tendsto (fun N => C * a N) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul ha
  have hCsmall : ∀ᶠ N in atTop, C * a N < ε / 4 :=
    (tendsto_order.mp hsmall).2 _ (by linarith)
  have hbounded : ∀ᶠ N in atTop, a N * G N < |L| + 1 :=
    (tendsto_order.mp hG).2 _ (by linarith [le_abs_self L])
  have hmain : Tendsto (fun N => c * (a N * G N)) atTop (𝓝 (c * L)) :=
    tendsto_const_nhds.mul hG
  have hclose := (Metric.tendsto_nhds.mp hmain) (ε / 2) (by linarith)
  filter_upwards [hCsmall, hbounded, hclose] with N hCs hVs hnear
  have h1 := weightedPrefix_error (hr₀ N) (hr₁ N) (T N) B c C δ
    (fun n _ => hC n)
  change |weightedPrefix (r N) (T N) B - c * G N| ≤ C + δ * G N at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (ha₀ N)
  have hdiff :
      |a N * weightedPrefix (r N) (T N) B - c * (a N * G N)| ≤
        C * a N + δ * (a N * G N) := by
    rw [show a N * weightedPrefix (r N) (T N) B - c * (a N * G N) =
      a N * (weightedPrefix (r N) (T N) B - c * G N) by ring,
      abs_mul, abs_of_nonneg (ha₀ N)]
    nlinarith only [h2]
  have herr := mul_lt_mul_of_pos_left hVs hδ
  rw [hδL] at herr
  rw [Real.dist_eq] at hnear ⊢
  exact lt_of_le_of_lt
    (abs_sub_le (a N * weightedPrefix (r N) (T N) B) (c * (a N * G N)) (c * L))
    (by linarith)

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.tendsto_weightedPrefix_of_affine_error

open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

private theorem exp_neg_sandwich {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  have hre : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos (by linarith only [Real.add_one_le_exp x])
  constructor
  · calc
      x / (1 + x) = 1 - 1 / (1 + x) := by
        field_simp
        ring
      _ ≤ _ := by linarith only [hre]
  · linarith only [Real.add_one_le_exp (-x)]

theorem tendsto_scale_exp_defect {j : ℝ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - Real.exp (-(j / (n + 1)))))
      atTop (𝓝 j) := by
  have hx : Tendsto (fun n : ℕ => j / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul j
  have hlow : Tendsto (fun n : ℕ => j / (1 + j / ((n : ℝ) + 1))) atTop (𝓝 j) := by
    have hu : Tendsto (fun n : ℕ => 1 + j / ((n : ℝ) + 1)) atTop (𝓝 (1 + (0 : ℝ))) :=
      tendsto_const_nhds.add hx
    simpa [Pi.div_def] using (tendsto_const_nhds (x := j)).div hu (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have hw : 0 < (n : ℝ) + 1 := by positivity
    have hl := (exp_neg_sandwich (div_nonneg hj.le hw.le)).1
    calc
      _ = ((n : ℝ) + 1) * ((j / (n + 1)) / (1 + j / (n + 1))) := by
        rw [← mul_div_assoc]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hw.le
  · intro n
    have hw : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ ≤ ((n : ℝ) + 1) * (j / (n + 1)) :=
        mul_le_mul_of_nonneg_left (exp_neg_sandwich (div_nonneg hj.le hw.le)).2 hw.le
      _ = _ := by field_simp

theorem tendsto_exp_quadratic_power {j : ℝ} (hj : 0 < j) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ) + 1))) ^ (h * (n+1)^2))
      atTop (𝓝 0) := by
  let b : ℝ := Real.exp (-(j * (h : ℝ)))
  have hb₀ : 0 ≤ b := (Real.exp_pos _).le
  have hb₁ : b < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact neg_neg_of_pos (mul_pos hj (by exact_mod_cast hh))
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb₁
  have hb' : Tendsto (fun n : ℕ => b ^ (n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hb.mul_const b
  convert hb' using 1
  funext n
  dsimp [b]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  have hw : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem geom_scale_identity (w r : ℝ) (hw : w ≠ 0) (hr : r < 1) (T : ℕ) :
    (1 / w) * (∑ n ∈ Finset.range T, r^(n+1)) =
      (r * (1-r^T)) / (w * (1-r)) := by
  have hd : 1-r ≠ 0 := (sub_pos.mpr hr).ne'
  have hg : (∑ n ∈ Finset.range T, r^(n+1)) = r * (∑ n ∈ Finset.range T, r^n) := by
    simp only [pow_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hg, ← geom_sum_mul_neg r T]
  field_simp

/-- The normalization used by Abel summation at both cutoffs W² and H W². -/
theorem tendsto_scaled_geom_quadratic {j : ℝ} (hj : 0 < j) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ)+1)) *
      ∑ i ∈ Finset.range (h*(n+1)^2), Real.exp (-(j / ((n : ℝ)+1)))^(i+1))
      atTop (𝓝 (1 / j)) := by
  have hx : Tendsto (fun n : ℕ => -(j / ((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul j).neg
  have hr : Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ)+1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hx
  have hnum : Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ)+1))) *
      (1 - Real.exp (-(j / ((n : ℝ)+1)))^(h*(n+1)^2))) atTop (𝓝 (1*(1-0) : ℝ)) :=
    hr.mul (tendsto_const_nhds.sub (tendsto_exp_quadratic_power hj hh))
  have hquot := hnum.div (tendsto_scale_exp_defect hj) hj.ne'
  have heq (n : ℕ) := geom_scale_identity ((n : ℝ)+1) (Real.exp (-(j / ((n : ℝ)+1))))
    (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hj (by positivity)))) (h*(n+1)^2)
  simp_rw [heq]
  simpa [Pi.div_def] using hquot

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.tendsto_scale_exp_defect
#print axioms OMA.CoinAnalytic489584.tendsto_exp_quadratic_power
#print axioms OMA.CoinAnalytic489584.tendsto_scaled_geom_quadratic
-- Append after FiniteLaplace, HistogramSuffix, WordSandwichSuffix,
-- AbelLimitSuffix, and GeometricScale (omit the repeated Mathlib imports).
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- The asymptotic slope of the actual cumulative H-word count determines
each exponential moment of the rescaled, finite set of denominations. -/
theorem tendsto_denomination_moment (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    (c : ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    {j : ℝ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (H⁻¹ : ℝ) *
      ∑ s ∈ denomPrefix D ((n+1)^2), Real.exp (-(j / ((n : ℝ)+1))) ^ s)
      atTop (𝓝 ((c * (1 / j)) ^ (H⁻¹ : ℝ))) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  let r (n : ℕ) : ℝ := Real.exp (-(j / ((n : ℝ)+1)))
  let B (n : ℕ) : ℝ := (orderedPrefix D H n).card
  let F (n : ℕ) : ℝ := ∑ s ∈ denomPrefix D ((n+1)^2), r n ^ s
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 ≤ r n := (Real.exp_pos _).le
  have hr' (n : ℕ) : r n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hf (n : ℕ) : 0 ≤ F n := Finset.sum_nonneg (fun s _ => pow_nonneg (hr _) s)
  have hcut {h : ℕ} (hh : 0 < h) :
      Tendsto (fun n : ℕ => a n * weightedPrefix (r n) (h*(n+1)^2) B)
        atTop (𝓝 (c * (1 / j))) :=
    tendsto_weightedPrefix_of_affine_error B c hB a r (fun n => h*(n+1)^2)
      (1 / j) ha hr hr' tendsto_one_div_add_atTop_nhds_zero_nat (tendsto_scaled_geom_quadratic hj hh)
  have hlo : Tendsto (fun n : ℕ => a n * weightedPrefix (r n) ((n+1)^2) B)
      atTop (𝓝 (c * (1 / j))) := by
    simpa only [one_mul] using hcut (h := 1) (by decide)
  have hs (n : ℕ) := word_laplace_sandwich D H ((n+1)^2) (hr n)
  have hpow : Tendsto (fun n : ℕ => a n * F n ^ H) atTop (𝓝 (c * (1 / j))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (hcut hH)
      (fun n => mul_le_mul_of_nonneg_left (hs n).1 (ha n))
      (fun n => mul_le_mul_of_nonneg_left (hs n).2 (ha n))
  have he (n : ℕ) : (a n * F n ^ H) ^ (H⁻¹ : ℝ) = (a n) ^ (H⁻¹ : ℝ) * F n := by
    rw [Real.mul_rpow (ha n) (pow_nonneg (hf n) H), Real.pow_rpow_inv_natCast (hf n) hH.ne']
  have ht := hpow.rpow_const (p := (H⁻¹ : ℝ)) (Or.inr (by positivity))
  simpa only [he] using ht

/-- The same limit in the variables of the polynomial test: each kth
monomial supplies the exponential rate k+1. -/
theorem tendsto_denomination_monomial (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    (c : ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) (k : ℕ) :
    Tendsto (fun n : ℕ => ∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ) + 1)) ^ (H⁻¹ : ℝ) * Real.exp (-((s : ℝ) / (n+1)))) *
        Real.exp (-((s : ℝ) / (n+1))) ^ k)
      atTop (𝓝 ((c * (1 / ((k : ℝ)+1))) ^ (H⁻¹ : ℝ))) := by
  have ht := tendsto_denomination_moment D hH c hB (j := (k : ℝ)+1) (by positivity)
  have he (n s : ℕ) : Real.exp (-((s : ℝ) / (n+1))) *
      Real.exp (-((s : ℝ) / (n+1))) ^ k = Real.exp (-(((k : ℝ)+1) / (n+1))) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  convert ht using 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, he]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.tendsto_denomination_moment
#print axioms OMA.CoinAnalytic489584.tendsto_denomination_monomial

namespace OMA.CoinAnalytic489584

/-- A trapezoid on [l,h] with a flat top on [a,b]. -/
noncomputable def momentWindow (l a b h x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - l) / (a - l)) ((h - x) / (h - b))))

theorem momentWindow_continuous (l a b h : ℝ) :
    Continuous (momentWindow l a b h) := by
  unfold momentWindow
  fun_prop

theorem momentWindow_bounds (l a b h x : ℝ) :
    0 ≤ momentWindow l a b h x ∧ momentWindow l a b h x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem momentWindow_zero {l a b h x : ℝ} (hla : l < a) (hbh : b < h)
    (hx : x ≤ l ∨ h ≤ x) : momentWindow l a b h x = 0 := by
  unfold momentWindow
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases hx with hx | hx
  · exact le_trans (min_le_left _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hla.le))
  · exact le_trans (min_le_right _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hbh.le))

theorem momentWindow_one {l a b h x : ℝ} (hla : l < a) (hbh : b < h)
    (hax : a ≤ x) (hxb : x ≤ b) : momentWindow l a b h x = 1 := by
  have h₁ : 1 ≤ (x - l) / (a - l) :=
    (le_div_iff₀ (sub_pos.mpr hla)).mpr (by linarith)
  have h₂ : 1 ≤ (h - x) / (h - b) :=
    (le_div_iff₀ (sub_pos.mpr hbh)).mpr (by linarith)
  rw [momentWindow, min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]

/-- The polynomial is nonpositive outside the cell, at most one everywhere
on the unit interval, and within 2ε of one on the central plateau. -/
theorem exists_moment_window_minorant {l a b h ε : ℝ} (hla : l < a)
    (hbh : b < h) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-2 * ε ≤ P.eval x ∧ P.eval x ≤ 1) ∧
      ((x ≤ l ∨ h ≤ x) → P.eval x ≤ 0) ∧
      ((a ≤ x ∧ x ≤ b) → 1 - 2 * ε ≤ P.eval x) := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1
    (momentWindow l a b h) (momentWindow_continuous l a b h).continuousOn ε hε
  refine ⟨Q - Polynomial.C ε, ?_⟩
  intro x hx
  have h₁ := (abs_lt.mp (hQ x hx)).1
  have h₂ := (abs_lt.mp (hQ x hx)).2
  have hb := momentWindow_bounds l a b h x
  simp only [Polynomial.eval_sub, Polynomial.eval_C]
  refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, ?_⟩
  · intro ho
    rw [momentWindow_zero hla hbh ho] at h₂
    linarith
  · intro hi
    rw [momentWindow_one hla hbh hi.1 hi.2] at h₁
    linarith

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.momentWindow_continuous
#print axioms OMA.CoinAnalytic489584.momentWindow_bounds
#print axioms OMA.CoinAnalytic489584.momentWindow_zero
#print axioms OMA.CoinAnalytic489584.momentWindow_one
#print axioms OMA.CoinAnalytic489584.exists_moment_window_minorant

open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

theorem finite_polynomial_moment {ι : Type*} (A : Finset ι) (w z : ι → ℝ)
    (P : Polynomial ℝ) :
    (∑ i ∈ A, w i * P.eval (z i)) =
      ∑ k ∈ P.support, P.coeff k * (∑ i ∈ A, w i * z i ^ k) := by
  classical
  calc
    _ = ∑ i ∈ A, ∑ k ∈ P.support, w i * (P.coeff k * z i ^ k) := by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    _ = ∑ k ∈ P.support, ∑ i ∈ A, w i * (P.coeff k * z i ^ k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The unit-interval coordinate is exp(-t). Its kth monomial therefore
multiplies the Gamma weight's exponential rate by k+1. -/
theorem reference_monomial_moment {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k) =
      (1 / ((k : ℝ) + 1)) ^ α * Real.Gamma α := by
  have he (t : ℝ) : t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k =
      t ^ (α - 1) * Real.exp (-(((k : ℝ) + 1) * t)) := by
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hα (by positivity)

theorem reference_monomial_integrable {α : ℝ} (hα : 0 < α) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k)
      (Set.Ioi 0) := by
  by_contra hn
  have hz := integral_undef hn
  rw [reference_monomial_moment hα k] at hz
  have hpos := mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1)) α)
    (Real.Gamma_pos_of_pos hα)
  exact hpos.ne' hz

/-- A finitely supported polynomial requires only its finitely many scalar
monomial limits. -/
theorem tendsto_finite_polynomial_moment {ι : Type*}
    (A : ℕ → Finset ι) (w z : ℕ → ι → ℝ) (m : ℕ → ℝ) (P : Polynomial ℝ)
    (hm : ∀ k, Tendsto (fun N => ∑ i ∈ A N, w N i * z N i ^ k)
      atTop (𝓝 (m k))) :
    Tendsto (fun N => ∑ i ∈ A N, w N i * P.eval (z N i)) atTop
      (𝓝 (∑ k ∈ P.support, P.coeff k * m k)) := by
  simp_rw [finite_polynomial_moment]
  exact tendsto_finsetSum _ (fun k _ => tendsto_const_nhds.mul (hm k))

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.finite_polynomial_moment
#print axioms OMA.CoinAnalytic489584.reference_monomial_moment
#print axioms OMA.CoinAnalytic489584.reference_monomial_integrable
#print axioms OMA.CoinAnalytic489584.tendsto_finite_polynomial_moment
