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
-- Append to the frozen AnalyticCore.
open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def gammaWeight (α t : ℝ) : ℝ := t^(α-1) * Real.exp (-t)
noncomputable def gammaTest (α : ℝ) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  gammaWeight α t * P.eval (Real.exp (-t))

private theorem gammaTest_expand (α : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    gammaTest α P t = ∑ k ∈ P.support, P.coeff k *
      (t^(α-1) * Real.exp (-t) * Real.exp (-t)^k) := by
  rw [gammaTest, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [gammaWeight]
  ring

theorem gammaTest_integrable {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) :
    IntegrableOn (gammaTest α P) (Set.Ioi 0) := by
  change Integrable (fun t => gammaTest α P t) (volume.restrict (Set.Ioi 0))
  simp_rw [gammaTest_expand]
  exact integrable_finsetSum _ (fun k _ => (reference_monomial_integrable hα k).const_mul _)

theorem gammaTest_integral {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) :
    (∫ t in Set.Ioi 0, gammaTest α P t) = ∑ k ∈ P.support, P.coeff k *
      ((1 / ((k : ℝ)+1))^α * Real.Gamma α) := by
  simp_rw [gammaTest_expand]
  rw [integral_finsetSum _ (fun k _ => (reference_monomial_integrable hα k).const_mul _)]
  simp_rw [integral_const_mul, reference_monomial_moment hα]

theorem tendsto_denomination_test (D : Set ℕ) {H : ℕ} (hH : 0 < H) {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) (P : Polynomial ℝ) :
    Tendsto (fun n : ℕ => ∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ)+1))^(H⁻¹ : ℝ) * Real.exp (-((s : ℝ) / (n+1)))) *
        P.eval (Real.exp (-((s : ℝ) / (n+1)))))
      atTop (𝓝 ((c^(H⁻¹ : ℝ) / Real.Gamma (H⁻¹ : ℝ)) *
        ∫ t in Set.Ioi 0, gammaTest (H⁻¹ : ℝ) P t)) := by
  let α : ℝ := (H : ℝ)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have he : (∑ k ∈ P.support, P.coeff k * ((c * (1 / ((k : ℝ)+1)))^α)) =
      c^α / Real.Gamma α * ∫ t in Set.Ioi 0, gammaTest α P t := by
    rw [gammaTest_integral hα, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.mul_rpow hc.le (by positivity)]
    field_simp
  rw [← he]
  exact tendsto_finite_polynomial_moment _ _ _ _ P (tendsto_denomination_monomial D hH c hB)

private theorem integral_lower_on_interval (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0))
    {u v m : ℝ} (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ m)
    (hpos : ∀ t ∈ Set.Ioi 0, 0 ≤ f t) (hlow : ∀ t ∈ Set.Icc u v, m ≤ f t) :
    (v-u)*m ≤ ∫ t in Set.Ioi 0, f t := by
  have hs : Set.Icc u v ⊆ Set.Ioi 0 := fun t ht => hu.trans_le ht.1
  have hleft := setIntegral_mono_of_nonneg (μ := volume)
    (fun (_ : ℝ) (_ : _ ∈ Set.Icc u v) => hm) hlow (hf.mono_set hs)
  have hright := setIntegral_mono_set hf
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos))
    (s := Set.Icc u v) (ae_of_all _ (fun _ ht => hs ht))
  rw [setIntegral_const, Real.volume_real_Icc_of_le huv, smul_eq_mul] at hleft
  exact hleft.trans hright

/-- The central interval contributes one half of its minimum density.
The polynomial may dip below zero by at most b outside it. -/
theorem gammaTest_lower {α a b : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 1 ≤ a) (P : Polynomial ℝ)
    (hpos : ∀ t ∈ Set.Ioi 0, -b ≤ P.eval (Real.exp (-t)))
    (hcore : ∀ t ∈ Set.Icc (a+1/4) (a+3/4), 1-b ≤ P.eval (Real.exp (-t))) :
    (1/2 : ℝ) * ((a+1)^(α-1) * Real.exp (-(a+1))) - b * Real.Gamma α ≤
      ∫ t in Set.Ioi 0, gammaTest α P t := by
  let m : ℝ := (a+1)^(α-1) * Real.exp (-(a+1))
  let J : Polynomial ℝ := P + Polynomial.C b
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hpos' (t : ℝ) (ht : t ∈ Set.Ioi 0) : 0 ≤ gammaTest α J t := by
    rw [gammaTest, show J.eval (Real.exp (-t)) = P.eval (Real.exp (-t)) + b by simp [J]]
    have hg : 0 ≤ gammaWeight α t := mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    exact mul_nonneg hg (by linarith only [hpos t ht])
  have hlow (t : ℝ) (ht : t ∈ Set.Icc (a+1/4) (a+3/4)) : m ≤ gammaTest α J t := by
    have ht₀ : 0 < t := by linarith only [ha, ht.1]
    have ht₁ : t ≤ a+1 := by linarith only [ht.2]
    have hg : m ≤ gammaWeight α t :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos ht₀ ht₁ (sub_nonpos.mpr hα'))
        (Real.exp_le_exp.mpr (neg_le_neg ht₁)) (Real.exp_pos _).le
        (Real.rpow_nonneg ht₀.le _)
    have he : 1 ≤ J.eval (Real.exp (-t)) := by
      simp only [J, Polynomial.eval_add, Polynomial.eval_C]
      linarith only [hcore t ht]
    exact hg.trans (le_mul_of_one_le_right (hm.trans hg) he)
  have hb := integral_lower_on_interval (gammaTest α J) (gammaTest_integrable hα J)
    (by linarith : 0 < a+1/4) (by linarith : a+1/4 ≤ a+3/4) hm hpos' hlow
  have hg : IntegrableOn (gammaWeight α) (Set.Ioi 0) := by
    change IntegrableOn (fun t : ℝ => t^(α-1) * Real.exp (-t)) (Set.Ioi 0)
    simpa using reference_monomial_integrable hα 0
  have hgi : (∫ t in Set.Ioi 0, gammaWeight α t) = Real.Gamma α := by
    simpa [gammaWeight] using reference_monomial_moment hα 0
  have he (t : ℝ) : gammaTest α J t = gammaTest α P t + b * gammaWeight α t := by
    simp only [gammaTest, J, Polynomial.eval_add, Polynomial.eval_C]
    ring
  simp_rw [he] at hb
  rw [integral_add (gammaTest_integrable hα P) (hg.const_mul b), integral_const_mul, hgi] at hb
  dsimp [m] at hb
  linarith only [hb]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.gammaTest_integrable
#print axioms OMA.CoinAnalytic489584.gammaTest_integral
#print axioms OMA.CoinAnalytic489584.tendsto_denomination_test
#print axioms OMA.CoinAnalytic489584.gammaTest_lower
-- Append after ReferenceBoundSuffix.
open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def denomCell (D : Set ℕ) (a W : ℕ) : Finset ℕ :=
  (denomPrefix D ((a+1)*W)).filter (fun s => a*W < s)

theorem mem_denomCell {D : Set ℕ} {a W s : ℕ} :
    s ∈ denomCell D a W ↔ s ∈ D ∧ a*W < s ∧ s ≤ (a+1)*W := by
  simp only [denomCell, Finset.mem_filter, mem_denomPrefix]
  tauto

private theorem test_le_cell (D : Set ℕ) (a n : ℕ) (α : ℝ) (P : Polynomial ℝ)
    (hupper : ∀ z ∈ Set.Icc (0 : ℝ) 1, P.eval z ≤ 1)
    (hoff : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (z ≤ Real.exp (-((a : ℝ) + 1)) ∨ Real.exp (-(a : ℝ)) ≤ z) → P.eval z ≤ 0) :
    (∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ)+1))^α * Real.exp (-((s : ℝ) / (n+1)))) *
        P.eval (Real.exp (-((s : ℝ) / (n+1))))) ≤
      ((1 / ((n : ℝ)+1))^α * Real.exp (-(a : ℝ))) * (denomCell D a (n+1)).card := by
  classical
  let A := denomPrefix D ((n+1)^2)
  let C := denomCell D a (n+1)
  let v : ℝ := (1 / ((n : ℝ)+1))^α
  let z (s : ℕ) : ℝ := Real.exp (-((s : ℝ) / (n+1)))
  have hw : 0 < (n : ℝ) + 1 := by positivity
  have hv : 0 ≤ v := Real.rpow_nonneg (by positivity) _
  have hunit (s : ℕ) : z s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  change (∑ s ∈ A, v * z s * P.eval (z s)) ≤ (v * Real.exp (-(a : ℝ))) * C.card
  calc
    _ ≤ ∑ s ∈ A, if s ∈ C then v * Real.exp (-(a : ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      by_cases hc : s ∈ C
      · rw [if_pos hc]
        have hl : (a : ℝ)*((n : ℝ)+1) ≤ s := by
          exact_mod_cast (mem_denomCell.mp hc).2.1.le
        have hz := Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hw).mpr hl))
        exact (mul_le_of_le_one_right (mul_nonneg hv (hunit s).1) (hupper _ (hunit s))).trans
          (mul_le_mul_of_nonneg_left hz hv)
      · rw [if_neg hc]
        have hd := (mem_denomPrefix.mp hs).1
        have ho : z s ≤ Real.exp (-((a : ℝ)+1)) ∨ Real.exp (-(a : ℝ)) ≤ z s := by
          by_cases hlow : a*(n+1) < s
          · have hu : (a+1)*(n+1) < s := by
              by_contra! hn
              exact hc (mem_denomCell.mpr ⟨hd, hlow, hn⟩)
            have hur : ((a : ℝ)+1)*((n : ℝ)+1) ≤ s := by exact_mod_cast hu.le
            exact Or.inl (Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hw).mpr hur)))
          · have hlr : (s : ℝ) ≤ (a : ℝ)*((n : ℝ)+1) := by exact_mod_cast (Nat.le_of_not_gt hlow)
            exact Or.inr (Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ hw).mpr hlr)))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv (hunit s).1) (hoff _ (hunit s) ho)
    _ = ∑ _s ∈ A.filter (· ∈ C), v * Real.exp (-(a : ℝ)) := by rw [Finset.sum_filter]
    _ ≤ ∑ _s ∈ C, v * Real.exp (-(a : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact (Finset.mem_filter.mp hs).2
      · intro _ _ _
        exact mul_nonneg hv (Real.exp_pos _).le
    _ = _ := by simp [mul_comm]

/-- A single positive constant is valid for every fixed cell. Only the
eventual threshold depends on its index. -/
theorem eventual_denomCell_lower (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ)+1)^(H⁻¹ : ℝ) * ((a : ℝ)+1)^((H⁻¹ : ℝ)-1) ≤
        (denomCell D a (n+1)).card := by
  let α : ℝ := (H : ℝ)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hα' : α ≤ 1 := by
    dsimp [α]
    rw [← one_div]
    exact (div_le_one (by positivity)).mpr hH'
  let κ := c^α / Real.Gamma α
  have hΓ := Real.Gamma_pos_of_pos hα
  have hκ : 0 < κ := div_pos (Real.rpow_pos_of_pos hc α) hΓ
  refine ⟨κ / (8 * Real.exp 1), by positivity, ?_⟩
  intro a ha
  let b : ℝ := a
  have hb : 1 ≤ b := by
    change (1 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha
  let M := (b+1)^(α-1) * Real.exp (-(b+1))
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := M / (8 * Real.Gamma α)
  have hδ : 0 < δ := div_pos hM (by positivity)
  obtain ⟨P, hp⟩ := exists_moment_window_minorant
    (l := Real.exp (-(b+1))) (a := Real.exp (-(b+3/4))) (b := Real.exp (-(b+1/4)))
    (h := Real.exp (-b)) (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_exp.mpr (by linarith)) hδ
  have hunit (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hlow := gammaTest_lower hα hα' hb P (b := 2*δ) (fun t ht => by
    have hw := (hp _ (hunit t ht.le)).1.1
    linarith only [hw]) (fun t ht => by
    have ht' : 0 ≤ t := by linarith only [hb, ht.1]
    have hz := (hp _ (hunit t ht')).2.2
      ⟨Real.exp_le_exp.mpr (neg_le_neg ht.2), Real.exp_le_exp.mpr (neg_le_neg ht.1)⟩
    exact hz)
  have hcost : (2*δ)*Real.Gamma α = M/4 := by
    dsimp [δ]
    field_simp
    <;> ring
  change (1/2 : ℝ) * M - (2*δ)*Real.Gamma α ≤ _ at hlow
  rw [hcost] at hlow
  have hpint : M/4 ≤ ∫ t in Set.Ioi 0, gammaTest α P t := by linarith only [hlow]
  have hlim := tendsto_denomination_test D hH hc hB P
  have hlt : κ*M/8 < κ * ∫ t in Set.Ioi 0, gammaTest α P t := by
    have h := mul_le_mul_of_nonneg_left hpint hκ.le
    nlinarith only [h, mul_pos hκ hM]
  have hf := (tendsto_order.mp hlim).1 _ hlt
  filter_upwards [hf] with n hn
  have hu := test_le_cell D a n α P (fun z hz => (hp z hz).1.2) (fun z hz => (hp z hz).2.1)
  have hrow := hn.le.trans hu
  let W : ℝ := (n : ℝ) + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hcancel : (1/W)^α * W^α = 1 := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/W) hW.le, one_div_mul_cancel hW.ne', Real.one_rpow]
  have he : Real.exp (-(b+1)) = Real.exp (-b) / Real.exp 1 := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hmul : 0 ≤ W^α / Real.exp (-b) := by positivity
  change κ/(8 * Real.exp 1) * W^α * (b+1)^(α-1) ≤ ((denomCell D a (n+1)).card : ℝ)
  calc
    _ = (κ*M/8) * (W^α / Real.exp (-b)) := by
      dsimp [M]
      rw [he]
      field_simp
      <;> ring
    _ ≤ (((1/W)^α * Real.exp (-b)) * (denomCell D a (n+1)).card) * (W^α / Real.exp (-b)) :=
      mul_le_mul_of_nonneg_right hrow hmul
    _ = _ := by
      rw [show (((1/W)^α * Real.exp (-b)) * (denomCell D a (n+1)).card) *
          (W^α / Real.exp (-b)) =
          ((1/W)^α * W^α) * (denomCell D a (n+1)).card *
          (Real.exp (-b) / Real.exp (-b)) by ring,
        hcancel, div_self (Real.exp_ne_zero _)]
      ring

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_denomCell
#print axioms OMA.CoinAnalytic489584.eventual_denomCell_lower
-- Append after CellBoundSuffix.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def denomBand (D : Set ℕ) (r W : ℕ) : Finset ℕ :=
  (denomPrefix D (2*r*W)).filter (fun s => r*W < s)

theorem mem_denomBand {D : Set ℕ} {r W s : ℕ} :
    s ∈ denomBand D r W ↔ s ∈ D ∧ r*W < s ∧ s ≤ 2*r*W := by
  simp only [denomBand, Finset.mem_filter, mem_denomPrefix]
  tauto

/-- Finite count of the r adjacent width-W cells inside (rW,2rW]. -/
theorem sum_cells_le_band (D : Set ℕ) (r W : ℕ) :
    (∑ a ∈ Finset.Ico r (2*r), (denomCell D a W).card) ≤ (denomBand D r W).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z : Σ _a : ℕ, ℕ => z.2)
  · rintro ⟨a,s⟩ hs
    obtain ⟨ha, ht⟩ := Finset.mem_sigma.mp hs
    obtain ⟨hr, ha'⟩ := Finset.mem_Ico.mp ha
    obtain ⟨hd, hl, hu⟩ := mem_denomCell.mp ht
    exact mem_denomBand.mpr ⟨hd, (Nat.mul_le_mul_right W hr).trans_lt hl,
      hu.trans (Nat.mul_le_mul_right W ha')⟩
  · rintro ⟨a,s⟩ hs ⟨b,t⟩ ht hst
    change s = t at hst
    subst t
    have ha := mem_denomCell.mp (Finset.mem_sigma.mp hs).2
    have hb := mem_denomCell.mp (Finset.mem_sigma.mp ht).2
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · have hx := Nat.mul_le_mul_right W (show a+1 ≤ b from h)
        exact False.elim ((not_lt_of_ge (ha.2.2.trans hx)) hb.2.1)
      · exact h
      · have hx := Nat.mul_le_mul_right W (show b+1 ≤ a from h)
        exact False.elim ((not_lt_of_ge (hb.2.2.trans hx)) ha.2.1)
    subst b
    rfl

theorem lower_denomBand (D : Set ℕ) {α K : ℝ} (hα : α ≤ 1) (hK : 0 ≤ K)
    {r W : ℕ} (hr : 0 < r)
    (hcells : ∀ a ∈ Finset.Ico r (2*r), K * (W:ℝ)^α * ((a:ℝ)+1)^(α-1) ≤
      ((denomCell D a W).card : ℝ)) :
    (K * (2 : ℝ)^(α-1)) * (W : ℝ)^α * (r:ℝ)^α ≤ (denomBand D r W).card := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let A := K * (W:ℝ)^α * (2*(r:ℝ))^(α-1)
  have hf (a : ℕ) (ha : a ∈ Finset.Ico r (2*r)) :
      A ≤ ((denomCell D a W).card : ℝ) := by
    have ha' : (a:ℝ)+1 ≤ 2*(r:ℝ) := by exact_mod_cast (show a+1 ≤ 2*r from (Finset.mem_Ico.mp ha).2)
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (a:ℝ)+1) ha'
      (sub_nonpos.mpr hα)
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg W) α))).trans
      (hcells a ha)
  have hn : (Finset.Ico r (2*r)).card = r := by rw [Nat.card_Ico]; omega
  calc
    _ = (r:ℝ)*A := by
      dsimp [A]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr'.le, Real.rpow_sub_one hr'.ne']
      field_simp
    _ = ∑ _a ∈ Finset.Ico r (2*r), A := by simp [hn]
    _ ≤ ∑ a ∈ Finset.Ico r (2*r), ((denomCell D a W).card : ℝ) := Finset.sum_le_sum hf
    _ ≤ (denomBand D r W).card := by exact_mod_cast sum_cells_le_band D r W

/-- The cell index selected by an integer numerator sum z produces
strictly negative offsets with magnitude between W and 3W. -/
theorem grid_target_cell_bounds {D : Set ℕ} {z s W : ℕ} (hW : 0 < W)
    (hs : s ∈ denomCell D (z/W+2) W) : s ∈ D ∧ z+W ≤ s ∧ s ≤ z+3*W := by
  obtain ⟨hd, hl, hu⟩ := mem_denomCell.mp hs
  have hquot := Nat.div_mul_le_self z W
  have hrem := Nat.mod_lt z hW
  have hdiv := Nat.mod_add_div z W
  have hdiv' : z % W + z / W * W = z := by simpa [Nat.mul_comm] using hdiv
  constructor
  · exact hd
  · constructor <;> nlinarith only [hl, hu, hquot, hrem, hdiv']

private theorem grid_target_index {q r W : ℕ} (_hW : 0 < W) {w : Fin q → ℕ}
    (hw : ∀ i, w i ≤ 2*r*W) : (∑ i, w i)/W + 3 ≤ (2*q+3)*r ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  have hs : (∑ i, w i) ≤ (2*q*r)*W := by
    calc
      _ ≤ ∑ _i : Fin q, 2*r*W := Finset.sum_le_sum (fun i _ => hw i)
      _ = _ := by simp; ring
  have hq : (∑ i, w i)/W ≤ 2*q*r := by
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hs)
  exact Or.inl (by nlinarith only [hq, show 1 ≤ r by omega])

/-- The r-dependence of the denominator lower cancels the q-fold numerator
lower exactly when α=1/(q+1). -/
theorem grid_scale_cancellation (q : ℕ) {u v W r : ℝ} (hW : 0 < W) (hr : 0 < r) :
    let α : ℝ := ((q+1 : ℕ) : ℝ)⁻¹
    (u*W^α*r^α)^q * (v*W^α*r^(α-1)) = (u^q*v)*W := by
  dsimp only
  let α : ℝ := ((q+1 : ℕ) : ℝ)⁻¹
  have hw : (W^α)^(q+1) = W := Real.rpow_inv_natCast_pow hW.le (by omega)
  have hrr : (r^α)^(q+1) = r := Real.rpow_inv_natCast_pow hr.le (by omega)
  change (u*W^α*r^α)^q * (v*W^α*r^(α-1)) = (u^q*v)*W
  rw [Real.rpow_sub_one hr.ne']
  calc
    _ = (u^q*v)*(W^α)^(q+1)*((r^α)^(q+1)/r) := by ring
    _ = _ := by rw [hw, hrr, div_self hr.ne', mul_one]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_denomBand
#print axioms OMA.CoinAnalytic489584.sum_cells_le_band
#print axioms OMA.CoinAnalytic489584.lower_denomBand
#print axioms OMA.CoinAnalytic489584.grid_target_cell_bounds
#print axioms OMA.CoinAnalytic489584.grid_scale_cancellation
-- Append after the frozen AnalyticCells.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- Raw ordered numerator words and one denominator coin, all at most X. -/
noncomputable def signedDisplays (D : Set ℕ) (q X W : ℕ) : Finset ((Fin q → ℕ) × ℕ) :=
  ((Fintype.piFinset (fun _ : Fin q => denomPrefix D X)).product (denomPrefix D X)).filter
    (fun e => (∑ i, e.1 i)+W ≤ e.2 ∧ e.2 ≤ (∑ i, e.1 i)+3*W)

theorem mem_signedDisplays {D : Set ℕ} {q X W : ℕ} {w : Fin q → ℕ} {s : ℕ} :
    (w,s) ∈ signedDisplays D q X W ↔
      (∀ i, w i ∈ D ∧ w i ≤ X) ∧ (s ∈ D ∧ s ≤ X) ∧
        (∑ i, w i)+W ≤ s ∧ s ≤ (∑ i, w i)+3*W := by
  constructor
  · intro he
    obtain ⟨hp, hstrip⟩ := Finset.mem_filter.mp he
    obtain ⟨hw, hs⟩ := Finset.mem_product.mp hp
    exact ⟨fun i => mem_denomPrefix.mp (Fintype.mem_piFinset.mp hw i), mem_denomPrefix.mp hs, hstrip⟩
  · rintro ⟨hw, hs, hstrip⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr (hw i)), mem_denomPrefix.mpr hs⟩, hstrip⟩

private noncomputable def gridWords (D : Set ℕ) (q r W : ℕ) : Finset (Fin q → ℕ) :=
  Fintype.piFinset (fun _ => denomBand D r W)

private noncomputable def gridLabels (D : Set ℕ) {q : ℕ} (W : ℕ) (w : Fin q → ℕ) : Finset ℕ :=
  denomCell D ((∑ i, w i)/W + 2) W

private theorem index_of_grid_word {D : Set ℕ} {q r W : ℕ} (hr : 0 < r) (hW : 0 < W)
    {w : Fin q → ℕ} (hw : w ∈ gridWords D q r W) :
    (∑ i, w i)/W + 3 ≤ (2*q+3)*r := by
  exact (grid_target_index hW (fun i => (mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)).2.2)).resolve_right hr.ne'

/-- Word boxes having different dyadic indices cannot encode the same actual
ordered display because their first numerator coordinates are in disjoint bands. -/
theorem sum_grid_words_le_signedDisplays (D : Set ℕ) {q W : ℕ} (hq : 0 < q) (hW : 0 < W)
    (J : ℕ) :
    (∑ j ∈ Finset.range J, ∑ w ∈ gridWords D q (2^j) W, (gridLabels D W w).card) ≤
      (signedDisplays D q ((2*q+3)*2^J*W) W).card := by
  classical
  let rows (j : ℕ) := (gridWords D q (2^j) W).sigma (gridLabels D W)
  have row_card (j : ℕ) : (rows j).card =
      ∑ w ∈ gridWords D q (2^j) W, (gridLabels D W w).card := Finset.card_sigma _ _
  simp_rw [← row_card, ← Finset.card_sigma]
  let encode (z : Σ _j : ℕ, Σ _w : Fin q → ℕ, ℕ) := (z.2.1,z.2.2)
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨j,w,s⟩ hz
    obtain ⟨hj, hrow⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hw, hs⟩ := Finset.mem_sigma.mp hrow
    have hj' : 2^j ≤ 2^J := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj).le
    have hr : 0 < 2^j := by positivity
    have hsize : (2*q+3)*2^j ≤ (2*q+3)*2^J := Nat.mul_le_mul_left _ hj'
    have hden := mem_denomCell.mp hs
    have hspan := grid_target_cell_bounds hW hs
    apply mem_signedDisplays.mpr
    refine ⟨?_, ⟨hden.1, ?_⟩, hspan.2⟩
    · intro i
      obtain ⟨hd, _, ht⟩ := mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)
      exact ⟨hd, ht.trans (Nat.mul_le_mul_right W
        ((Nat.mul_le_mul_right (2^j) (show 2 ≤ 2*q+3 by omega)).trans hsize))⟩
    · have hi := index_of_grid_word hr hW hw
      exact hden.2.2.trans (Nat.mul_le_mul_right W (hi.trans hsize))
  · rintro ⟨j,w,s⟩ hz ⟨k,w',s'⟩ hz' he
    have ew : w = w' := congrArg Prod.fst he
    have es : s = s' := congrArg Prod.snd he
    subst w'
    subst s'
    have hw := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz).2).1
    have hw' := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz').2).1
    let i : Fin q := ⟨0, hq⟩
    have hj := mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)
    have hk := mem_denomBand.mp (Fintype.mem_piFinset.mp hw' i)
    have hp (l m : ℕ) (h : l < m) : (2 * 2^l)*W ≤ (2^m)*W := by
      apply Nat.mul_le_mul_right
      calc
        2*2^l = 2^(l+1) := by rw [pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) h
    have ej : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have hsep := hp j k h
        exact False.elim ((not_lt_of_ge (hj.2.2.trans hsep)) hk.2.1)
      · exact h
      · have hsep := hp k j h
        exact False.elim ((not_lt_of_ge (hk.2.2.trans hsep)) hj.2.1)
    subst k
    rfl

private theorem grid_scale_lower (D : Set ℕ) (q : ℕ) {W r : ℕ} (hW : 0 < W) (hr : 0 < r)
    (K : ℝ) (hK : 0 < K)
    (cells : ∀ i : ℕ, 1 ≤ i → i+1 ≤ (2*q+3)*r →
      K*(W:ℝ)^(((q+1:ℕ):ℝ)⁻¹)*((i:ℝ)+1)^(((q+1:ℕ):ℝ)⁻¹-1) ≤
        (denomCell D i W).card) :
    let α := (((q+1:ℕ):ℝ)⁻¹)
    ((K*(2:ℝ)^(α-1))^q * (K*((2*q+3:ℕ):ℝ)^(α-1))) * W ≤
      ∑ w ∈ gridWords D q r W, ((gridLabels D W w).card : ℝ) := by
  let α : ℝ := ((q+1:ℕ):ℝ)⁻¹
  let u := K*(2:ℝ)^(α-1)
  let v := K*((2*q+3:ℕ):ℝ)^(α-1)
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hα : α ≤ 1 := by
    dsimp [α]
    rw [← one_div]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (show 1 ≤ q+1 by omega)
  have hband : u*(W:ℝ)^α*(r:ℝ)^α ≤ (denomBand D r W).card := by
    apply lower_denomBand D hα hK.le hr
    intro a ha
    have hab := Finset.mem_Ico.mp ha
    exact cells a (hr.trans_le hab.1)
      (hab.2.trans_le (Nat.mul_le_mul_right r (show 2 ≤ 2*q+3 by omega)))
  let T := v*(W:ℝ)^α*(r:ℝ)^(α-1)
  have hT : 0 ≤ T := by dsimp [T,v]; positivity
  have hden (w : Fin q → ℕ) (hw : w ∈ gridWords D q r W) :
      T ≤ ((gridLabels D W w).card : ℝ) := by
    let i := (∑ j, w j)/W + 2
    have hi : i+1 ≤ (2*q+3)*r := index_of_grid_word hr hW hw
    have hie : (i:ℝ)+1 ≤ ((2*q+3:ℕ):ℝ)*(r:ℝ) := by exact_mod_cast hi
    have hd : ((2*q+3:ℕ):ℝ) ≥ 0 := Nat.cast_nonneg _
    have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i:ℝ)+1) hie
      (sub_nonpos.mpr hα)
    calc
      T = K*(W:ℝ)^α * (((2*q+3:ℕ):ℝ)*(r:ℝ))^(α-1) := by
        dsimp only [T,v]
        rw [Real.mul_rpow hd hr'.le]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl
        (mul_nonneg hK.le (Real.rpow_nonneg hW'.le _))).trans (cells i (Nat.succ_le_succ (Nat.zero_le _)) hi)
  change (u^q*v)*(W:ℝ) ≤ _
  calc
    _ = (u*(W:ℝ)^α*(r:ℝ)^α)^q*T := (grid_scale_cancellation q (u := u) (v := v) hW' hr').symm
    _ ≤ ((denomBand D r W).card : ℝ)^q*T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [u]; positivity) hband q) hT
    _ = ∑ _w ∈ gridWords D q r W, T := by
      simp [gridWords]
    _ ≤ _ := Finset.sum_le_sum hden

/-- For any requested incidence rate the signed strip at cutoff X=CW contains
that many actual word displays per unit width, for all sufficiently large W.
The constant integer C is chosen before W tends to infinity. -/
theorem eventual_signedDisplays_lower (D : Set ℕ) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D (q+1) n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    (K : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      K*(n+1) ≤ (signedDisplays D q (C*(n+1)) (n+1)).card := by
  classical
  let α : ℝ := ((q+1:ℕ):ℝ)⁻¹
  obtain ⟨k, hk, hcell⟩ := eventual_denomCell_lower D (H := q+1) (by omega) hc hB
  let v : ℝ := (k*(2:ℝ)^(α-1))^q * (k*((2*q+3:ℕ):ℝ)^(α-1))
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt ((K:ℝ)/v)
  have hslope : (K:ℝ) ≤ J*v := ((div_lt_iff₀ hv).mp hJ).le
  let C := (2*q+3)*2^J
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 1 C,
      k*((n:ℝ)+1)^α * ((i:ℝ)+1)^(α-1) ≤ (denomCell D i (n+1)).card :=
    (Filter.eventually_all_finset _).mpr (fun i hi => hcell i (Finset.mem_Icc.mp hi).1)
  filter_upwards [hall] with n hn
  let W := n+1
  have hW : 0 < W := by dsimp [W]; omega
  have each (j : ℕ) (hj : j ∈ Finset.range J) : v*(W:ℝ) ≤
      ∑ w ∈ gridWords D q (2^j) W, ((gridLabels D W w).card : ℝ) := by
    apply grid_scale_lower D q hW (by positivity) k hk
    intro i hi hi'
    have hU : (2*q+3)*2^j ≤ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Finset.mem_range.mp hj).le)
    have hmem := Finset.mem_Icc.mpr ⟨hi,(by omega : i ≤ C)⟩
    simpa only [α, W, Nat.cast_succ] using hn i hmem
  have hlast := sum_grid_words_le_signedDisplays D hq hW J
  have hr : (K:ℝ)*(W:ℝ) ≤ ((signedDisplays D q (C*W) W).card : ℝ) := calc
    _ ≤ (J:ℝ)*v*(W:ℝ) := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg _)
    _ = ∑ _j ∈ Finset.range J, v*(W:ℝ) := by simp; ring
    _ ≤ _ := (Finset.sum_le_sum each).trans (by exact_mod_cast hlast)
  exact_mod_cast hr

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_signedDisplays
#print axioms OMA.CoinAnalytic489584.sum_grid_words_le_signedDisplays
#print axioms OMA.CoinAnalytic489584.eventual_signedDisplays_lower
