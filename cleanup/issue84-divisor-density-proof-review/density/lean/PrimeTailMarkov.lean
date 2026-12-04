import ConditionalPrimeTail

/-! Frequency form of the prime-tail bound on a periodic class. -/

namespace A382837Density

open Finset Filter A071324.Density
open scoped Topology

theorem weightedMean_const (F : ℕ → Prop) (a : ℝ) (N : ℕ) :
    weightedMean F (fun _ => a) N = a * freq F N := by
  classical
  simp only [weightedMean, freq, tally, sum_const, nsmul_eq_mul]
  ring

/-- A deterministic enclosure K + f controls the frequency of a bad subset of F. -/
theorem weightedMarkov {F E : ℕ → Prop} {K b : ℝ} {f : ℕ → ℝ} (hK : 0 ≤ K)
    (hf : ∀ n, 0 ≤ f n)
    (hbad : ∀ n, 0 < n → F n → E n → b ≤ K + f n) (N : ℕ) :
    b * freq (fun n => F n ∧ E n) N ≤ K * freq F N + weightedMean F f N := by
  classical
  let B := (Icc 1 N).filter (fun n => F n ∧ E n)
  let U := (Icc 1 N).filter F
  have hsub : B ⊆ U := by
    intro n hn
    obtain ⟨hi,hF,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,hF⟩
  have hsum : (B.card : ℝ)*b ≤ ∑ n ∈ U, (K+f n) := by
    calc
      _ = ∑ _n ∈ B, b := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, (K+f n) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hi,hF,hE⟩ := mem_filter.mp hn
        exact hbad n (mem_Icc.mp hi).1 hF hE
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => add_nonneg hK (hf n))
  have hcard : tally (fun n => F n ∧ E n) N = B.card := by
    unfold tally
    apply congrArg Finset.card
    ext n
    simp only [B, mem_filter]
  calc
    _ = ((B.card : ℝ)*b) / N := by unfold freq; rw [hcard]; ring
    _ ≤ (∑ n ∈ U, (K+f n)) / N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by rw [← weightedMean_const, ← weightedMean_add]; rfl

/-- On a periodic prime-supported family, the proportion with an enclosure at least
b is eventually at most d(F) times (K + 1/Z)/b, with any fixed positive slack. -/
theorem eventually_freq_conditional_tail_bad_le {F E : ℕ → Prop} {m Z : ℕ}
    {K b : ℝ} (hm : 0 < m) (hZ : 0 < Z) (hK : 0 ≤ K) (hb : 0 < b)
    (hper : Function.Periodic F m) (hsupport : ∀ p : ℕ, p.Prime → Z < p → m.Coprime p)
    (hbad : ∀ n, 0 < n → F n → E n → b ≤ K + primeTail Z n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, freq (fun n => F n ∧ E n) N ≤
      periodMean F m * (K + 1/(Z : ℝ)) / b + ε := by
  have hδ : 0 < ε*b/2 := by positivity
  have htail := eventually_weightedMean_primeTail_le hm hZ hper hsupport (ε*b/2) hδ
  have hconst : Tendsto (fun N => K * freq F N) atTop (𝓝 (K * periodMean F m)) :=
    tendsto_const_nhds.mul (tendsto_freq_periodic hm hper)
  have hnear := Metric.tendsto_nhds.mp hconst (ε*b/2) hδ
  filter_upwards [htail, hnear] with N ht hc
  rw [Real.dist_eq] at hc
  have hc' := (abs_lt.mp hc).2
  have h := weightedMarkov hK (primeTail_nonneg Z) hbad N
  have hres : freq (fun n => F n ∧ E n) N ≤
      (K * periodMean F m + periodMean F m / (Z : ℝ) + ε*b)/b := by
    apply (le_div_iff₀ hb).mpr
    linarith only [ht,hc',h]
  calc
    _ ≤ _ := hres
    _ = _ := by
      have hZr : (Z : ℝ) ≠ 0 := by exact_mod_cast hZ.ne'
      field_simp [hb.ne', hZr]

end A382837Density
