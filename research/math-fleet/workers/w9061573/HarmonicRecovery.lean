import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset Asymptotics
open scoped BigOperators Topology

namespace Erdos25HarmonicRecovery

noncomputable section

def weight (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
def total (N : ℕ) : ℝ := ∑ i ∈ range N, weight i
def mass (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ range N, f i * weight i
def mean (f : ℕ → ℝ) (N : ℕ) : ℝ := (∑ i ∈ range N, f i) / (N : ℝ)

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private theorem mean_mul (f : ℕ → ℝ) (N : ℕ) :
    mean f N * (N : ℝ) = ∑ i ∈ range N, f i := by
  cases N with
  | zero => simp [mean]
  | succ n => exact div_mul_cancel₀ _ (by positivity)

/-- Abel summation with the terminal prefix mean displayed explicitly. -/
theorem abel (f : ℕ → ℝ) (N : ℕ) :
    mass f N = mean f N + ∑ i ∈ range N, mean f i * weight i := by
  induction N with
  | zero => simp [mass, mean]
  | succ n ih =>
    have h₁ := mean_mul f (n + 1)
    rw [Nat.cast_succ, sum_range_succ] at h₁
    have h₂ := mean_mul f n
    have hstep : mean f (n + 1) * ((n : ℝ) + 1)
        = mean f n * (n : ℝ) + f n := by linarith
    have hmass : mass f (n + 1) = mass f n + f n * weight n := sum_range_succ _ _
    rw [hmass, ih, sum_range_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [weight]
    field_simp [hn]
    nlinarith [hstep]

theorem tendsto_total : Tendsto total atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Positive weights of divergent total preserve the limit of their input sequence. -/
theorem weighted_error {u w : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hw : ∀ i, 0 < w i)
    (hW : Tendsto (fun N => ∑ i ∈ range N, w i) atTop atTop) :
    Tendsto (fun N => (∑ i ∈ range N, (u i - L) * w i) /
      (∑ i ∈ range N, w i)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun i => u i - L) atTop (𝓝 0) := by
    simpa using hu.sub_const L
  have ho : (fun i => (u i - L) * w i) =o[atTop] w := by
    apply Asymptotics.isLittleO_of_tendsto
    · intro i hi
      exact ((hw i).ne' hi).elim
    · apply h0.congr'
      filter_upwards with i
      field_simp [(hw i).ne']
  exact (ho.sum_range (fun i => (hw i).le) hW).tendsto_div_nhds_zero

/-- Natural density implies density with the exact finite harmonic denominator. -/
theorem harmonic_of_mean {f : ℕ → ℝ} {L : ℝ} (hu : Tendsto (mean f) atTop (𝓝 L)) :
    Tendsto (fun N => mass f N / total N) atTop (𝓝 L) := by
  have he := weighted_error hu weight_pos tendsto_total
  have hb : Tendsto (fun n => mean f n / total n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hu.mul (tendsto_inv_atTop_zero.comp tendsto_total)
  have hc : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
  have hall : Tendsto (fun n => L + mean f n / total n +
      (∑ i ∈ range n, (mean f i - L) * weight i) / total n) atTop (𝓝 L) := by
    simpa [total, add_zero] using (hc.add hb).add he
  apply hall.congr'
  filter_upwards [(tendsto_atTop.1 tendsto_total) 1] with n hn
  have hne : total n ≠ 0 := by linarith
  have hs : (∑ i ∈ range n, (mean f i - L) * weight i) =
      (∑ i ∈ range n, mean f i * weight i) - L * total n := by
    simp only [sub_mul, sum_sub_distrib, total, mul_sum]
  rw [hs, abel]
  field_simp [hne]
  ring

private theorem total_eq_harmonic (n : ℕ) : total n = (harmonic n : ℝ) := by
  simp [total, weight, harmonic, one_div]

theorem harmonic_over_log :
    Tendsto (fun n : ℕ => total n / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => total n - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [total_eq_harmonic] using Real.tendsto_harmonic_sub_log
  have hz : Tendsto (fun n : ℕ => (total n - Real.log n) / Real.log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hg.mul (tendsto_inv_atTop_zero.comp hlog)
  have h1 : Tendsto (fun n : ℕ => (total n - Real.log n) / Real.log n + 1) atTop (𝓝 1) := by
    simpa using hz.add_const 1
  apply h1.congr'
  filter_upwards [(tendsto_atTop.1 hlog) 1] with n hn
  have hn0 : Real.log (n : ℝ) ≠ 0 := by linarith
  field_simp [hn0]
  ring

/-- The same conclusion with the logarithmic denominator in Erdős problem 25. -/
theorem logarithmic_of_mean {f : ℕ → ℝ} {L : ℝ} (hu : Tendsto (mean f) atTop (𝓝 L)) :
    Tendsto (fun N => mass f N / Real.log N) atTop (𝓝 L) := by
  have h : Tendsto (fun n : ℕ => (mass f n / total n) * (total n / Real.log n))
      atTop (𝓝 L) := by simpa using (harmonic_of_mean hu).mul harmonic_over_log
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 tendsto_total) 1] with n hn
  have hne : total n ≠ 0 := by linarith
  rw [← mul_div_assoc, div_mul_cancel₀ _ hne]

private theorem sum_positive (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, g k = ∑ i ∈ range N, g (i+1) := by
  have h : Icc 1 N = Ico 1 (N + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

open scoped Classical in
/-- Matches the positive prefix-count trace used for the literal disjoint rays. -/
theorem logarithmic_of_prefix_counts (A : Set ℕ) {L : ℝ}
    (h : Tendsto (fun N : ℕ => ((((Icc 1 N).filter (· ∈ A)).card : ℕ) : ℝ) / N)
      atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ k ∈ (Icc 1 N).filter (· ∈ A), (k : ℝ)⁻¹) /
      Real.log N) atTop (𝓝 L) := by
  classical
  let f : ℕ → ℝ := fun i => if i+1 ∈ A then 1 else 0
  have hm (N : ℕ) : mean f N = ((((Icc 1 N).filter (· ∈ A)).card : ℕ) : ℝ) / N := by
    unfold mean
    congr 1
    change (∑ i ∈ range N, if i+1 ∈ A then (1:ℝ) else 0) = _
    rw [← sum_positive (fun k => if k ∈ A then 1 else 0) N, ← Finset.sum_filter]
    simp
  have hn : Tendsto (mean f) atTop (𝓝 L) := h.congr' (.of_forall fun N => (hm N).symm)
  apply (logarithmic_of_mean hn).congr'
  filter_upwards with N
  congr 1
  rw [mass, Finset.sum_filter, sum_positive]
  apply sum_congr rfl
  intro i hi
  by_cases ha : i+1 ∈ A <;> simp [f, weight, ha, one_div]

open scoped Classical in
/-- The conclusion unfolds to the official Set.HasLogDensity predicate: the term
    at zero vanishes, and dividing each summand by log N agrees with division
    after summation. No results or admitted declarations from formal-conjectures
    are imported into this file. -/
theorem canonical_of_prefix_counts (A : Set ℕ) {L : ℝ}
    (h : Tendsto (fun N : ℕ => ((((Icc 1 N).filter (· ∈ A)).card : ℕ) : ℝ) / N)
      atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ k ∈ (Iic N).filter (· ∈ A), (k : ℝ)⁻¹ / Real.log N)
      atTop (𝓝 L) := by
  classical
  apply (logarithmic_of_prefix_counts A h).congr'
  filter_upwards with N
  change _ / Real.log N = ∑ k ∈ (Iic N).filter (· ∈ A), (k : ℝ)⁻¹ / Real.log N
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  have hset : Iic N = insert 0 (Icc 1 N) := by
    ext k
    simp only [mem_Iic, mem_insert, mem_Icc]
    omega
  have hzero : (0:ℕ) ∉ Icc 1 N := by simp
  simp [Finset.sum_filter, hset, sum_insert hzero]

end

#print axioms logarithmic_of_mean
#print axioms canonical_of_prefix_counts

end Erdos25HarmonicRecovery
