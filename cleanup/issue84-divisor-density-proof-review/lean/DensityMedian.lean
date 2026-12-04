import A071324Statement

/-! Finite-frequency estimates for the median of a uniformly approximable sequence. -/

open Filter
open scoped Topology

namespace A071324.Density

noncomputable def tally (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter P).card

noncomputable def freq (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (tally P N : ℝ) / (N : ℝ)

noncomputable def periodCount (P : ℕ → Prop) (q : ℕ) : ℕ := by
  classical
  exact ((Finset.range q).filter P).card

noncomputable def periodMean (P : ℕ → Prop) (q : ℕ) : ℝ :=
  (periodCount P q : ℝ) / (q : ℝ)

def SmallBands (f : ℕ → ℝ) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N in atTop, freq (fun n => |f n - t| < δ) N < ε

theorem freq_cover (P Q R : ℕ → Prop) (N : ℕ)
    (h : ∀ n, 0 < n → P n → Q n ∨ R n) :
    freq P N ≤ freq Q N + freq R N := by
  classical
  have hsub : (Finset.Icc 1 N).filter P ⊆
      (Finset.Icc 1 N).filter Q ∪ (Finset.Icc 1 N).filter R := by
    intro n hn
    obtain ⟨hn, hP⟩ := Finset.mem_filter.mp hn
    rcases h n (Finset.mem_Icc.mp hn).1 hP with hQ | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hR⟩)
  have hcard : tally P N ≤ tally Q N + tally R N :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)

theorem freq_disagreement (P Q R : ℕ → Prop) (N : ℕ)
    (hp : ∀ n, 0 < n → P n → Q n ∨ R n)
    (hq : ∀ n, 0 < n → Q n → P n ∨ R n) :
    |freq P N - freq Q N| ≤ freq R N := by
  have h1 := freq_cover P Q R N hp
  have h2 := freq_cover Q P R N hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tally_add_period {P : ℕ → Prop} {q : ℕ}
    (hp : Function.Periodic P q) (N : ℕ) :
    tally P (N + q) = tally P N + periodCount P q := by
  classical
  have hsplit : Finset.Icc 1 (N + q) =
      Finset.Icc 1 N ∪ Finset.Ico (N + 1) ((N + 1) + q) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hd : Disjoint ((Finset.Icc 1 N).filter P)
      ((Finset.Ico (N + 1) ((N + 1) + q)).filter P) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hleft hright
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hleft).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hright).1).1
    omega
  unfold tally periodCount
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hd,
    Nat.filter_Ico_card_eq_of_periodic (N + 1) q P hp, Nat.count_eq_card_filter_range]

theorem tally_period_blocks {P : ℕ → Prop} {q : ℕ}
    (hp : Function.Periodic P q) (k : ℕ) :
    tally P (q * k) = k * periodCount P q := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [Nat.mul_succ, tally_add_period hp, ih, Nat.succ_mul]

theorem tally_mono (P : ℕ → Prop) : Monotone (tally P) := by
  classical
  intro n m hnm
  unfold tally
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans hnm⟩, hp⟩

theorem frequencyAbove_eq_freq (t : ℝ) :
    A071324.frequencyAbove t =
      freq (fun n => t < (A071324.chi n : ℝ) / (n : ℝ)) := by
  rfl

theorem abs_freq_sub_periodMean_le {P : ℕ → Prop} {q N : ℕ}
    (hq : 0 < q) (hN : 0 < N) (hp : Function.Periodic P q) :
    |freq P N - periodMean P q| ≤ (periodCount P q : ℝ) / (N : ℝ) := by
  let k := N / q
  let c := periodCount P q
  let v := tally P N
  have hd : q * k + N % q = N := Nat.div_add_mod N q
  have hrem := Nat.mod_lt N hq
  have hnlo : q * k ≤ N := by omega
  have hnhi : N ≤ q * (k + 1) := by rw [Nat.mul_succ]; omega
  have hvlo : k * c ≤ v := by
    calc k * c = tally P (q * k) := (tally_period_blocks hp k).symm
         _ ≤ v := tally_mono P hnlo
  have hvhi : v ≤ (k + 1) * c := by
    calc v ≤ tally P (q * (k + 1)) := tally_mono P hnhi
         _ = (k + 1) * c := tally_period_blocks hp (k + 1)
  have hr1 : (q : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnlo
  have hr2 : (N : ℝ) ≤ (q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hnhi
  have hr3 : (k : ℝ) * (c : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvlo
  have hr4 : (v : ℝ) ≤ ((k : ℝ) + 1) * (c : ℝ) := by exact_mod_cast hvhi
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  have habs : |(v : ℝ) * q - (N : ℝ) * c| ≤ (c : ℝ) * q := by
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right hr2 hc0,
                       mul_le_mul_of_nonneg_right hr3 hq0.le]
    · nlinarith only [mul_le_mul_of_nonneg_right hr1 hc0,
                       mul_le_mul_of_nonneg_right hr4 hq0.le]
  change |(v : ℝ) / N - (c : ℝ) / q| ≤ (c : ℝ) / N
  have hsplit : (v : ℝ) / N - (c : ℝ) / q =
      ((v : ℝ) * q - (N : ℝ) * c) / ((N : ℝ) * q) := by
    field_simp [hn0.ne', hq0.ne'] <;> ring
  rw [hsplit, abs_div, abs_of_pos (mul_pos hn0 hq0)]
  calc
    _ ≤ ((c : ℝ) * q) / ((N : ℝ) * q) :=
      div_le_div_of_nonneg_right habs (mul_pos hn0 hq0).le
    _ = _ := by field_simp [hn0.ne', hq0.ne'] <;> ring

theorem tendsto_freq_periodic {P : ℕ → Prop} {q : ℕ}
    (hq : 0 < q) (hp : Function.Periodic P q) :
    Tendsto (freq P) atTop (𝓝 (periodMean P q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp
    (tendsto_const_div_atTop_nhds_zero_nat (periodCount P q : ℝ)) ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with N hN hs
  rw [Real.dist_eq]
  have hu := abs_freq_sub_periodMean_le hq hN hp
  have hnon : 0 ≤ (periodCount P q : ℝ) / (N : ℝ) := by positivity
  have he : (periodCount P q : ℝ) / (N : ℝ) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnon] using hs
  exact lt_of_le_of_lt hu he

/-- Approximation on the positive integers; the periodic functions extend to all naturals. -/
def PeriodicApprox (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 0 < q ∧ ∃ g : ℕ → ℝ,
    Function.Periodic g q ∧ ∀ n, 0 < n → |f n - g n| < ε

theorem threshold_approx_bound (f g : ℕ → ℝ) (t δ : ℝ) (hδ : 0 < δ)
    (hclose : ∀ n, 0 < n → |f n - g n| < δ) (N : ℕ) :
    |freq (fun n => t < f n) N - freq (fun n => t < g n) N| ≤
      freq (fun n => |f n - t| < δ) N := by
  apply freq_disagreement
  · intro n hn hf
    by_cases hg : t < g n
    · exact Or.inl hg
    · right
      have hc := abs_lt.mp (hclose n hn)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro n hn hg
    by_cases hf : t < f n
    · exact Or.inl hf
    · right
      have hc := abs_lt.mp (hclose n hn)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem threshold_change_bound (f : ℕ → ℝ) (u t δ : ℝ) (hδ : 0 < δ)
    (hnear : |u - t| < δ) (N : ℕ) :
    |freq (fun n => u < f n) N - freq (fun n => t < f n) N| ≤
      freq (fun n => |f n - t| < δ) N := by
  have hud := abs_lt.mp hnear
  apply freq_disagreement
  · intro n _ hu
    by_cases ht : t < f n
    · exact Or.inl ht
    · exact Or.inr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · intro n _ ht
    by_cases hu : u < f n
    · exact Or.inl hu
    · exact Or.inr (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem tail_has_density (f : ℕ → ℝ) (ha : PeriodicApprox f) (hb : SmallBands f) (t : ℝ) :
    ∃ d : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 d) := by
  have hc : CauchySeq (freq (fun n => t < f n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hband⟩ := hb t (ε / 4) (by positivity)
    obtain ⟨q, hq, g, hg, hclose⟩ := ha δ hδ
    let P : ℕ → Prop := fun n => t < g n
    have hP : Function.Periodic P q := by intro n; change (t < g (n + q)) = (t < g n); rw [hg n]
    have hmean := Metric.tendsto_nhds.mp (tendsto_freq_periodic hq hP) (ε / 4) (by positivity)
    have hnear : ∀ᶠ N in atTop,
        |freq (fun n => t < f n) N - periodMean P q| < ε / 2 := by
      filter_upwards [hband, hmean] with N hbN hmN
      rw [Real.dist_eq] at hmN
      have hN := abs_le.mp (threshold_approx_bound f g t δ hδ hclose N)
      change |freq (fun n => t < g n) N - periodMean P q| < ε / 4 at hmN
      have hm := abs_lt.mp hmN
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, ?_⟩
    intro m hm n hn
    have h1 := abs_lt.mp (hN m hm)
    have h2 := abs_lt.mp (hN n hn)
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨_, hc.tendsto_limUnder⟩

theorem exists_continuous_tail (f : ℕ → ℝ) (ha : PeriodicApprox f) (hb : SmallBands f) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ t : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 (F t)) := by
  choose F hF using tail_has_density f ha hb
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hband⟩ := hb t (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro u hu
  rw [Real.dist_eq] at hu ⊢
  have hh : Tendsto (fun N => |freq (fun n => u < f n) N - freq (fun n => t < f n) N|)
      atTop (𝓝 |F u - F t|) := ((hF u).sub (hF t)).abs
  have hle : |F u - F t| ≤ ε / 2 := by
    apply le_of_tendsto hh
    filter_upwards [hband] with N hN
    exact (threshold_change_bound f u t δ hδ hu N).trans hN.le
  linarith

theorem freq_eq_one_of_all {P : ℕ → Prop} (h : ∀ n, 0 < n → P n) {N : ℕ} (hN : 0 < N) :
    freq P N = 1 := by
  classical
  unfold freq tally
  rw [Finset.filter_eq_self.mpr (fun n hn => h n (Finset.mem_Icc.mp hn).1)]
  simp [Nat.card_Icc, hN.ne']

theorem freq_eq_zero_of_none {P : ℕ → Prop} (h : ∀ n, 0 < n → ¬P n) (N : ℕ) :
    freq P N = 0 := by
  classical
  unfold freq tally
  have hset : (Finset.Icc 1 N).filter P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    exact h n (Finset.mem_Icc.mp hn).1 hp
  simp [hset]

theorem median_of_periodicApprox_smallBands (f : ℕ → ℝ)
    (ha : PeriodicApprox f) (hb : SmallBands f)
    (a b : ℝ) (hab : a ≤ b) (hbound : ∀ n, 0 < n → a ≤ f n ∧ f n ≤ b) :
    ∃ t : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 ((1 : ℝ) / 2)) := by
  obtain ⟨F, hcont, hF⟩ := exists_continuous_tail f ha hb
  have hlo : F (a - 1) = 1 := by
    apply tendsto_nhds_unique (hF (a - 1))
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (freq_eq_one_of_all (fun n hn => by have := (hbound n hn).1; linarith) hN).symm
  have hhi : F (b + 1) = 0 := by
    apply tendsto_nhds_unique (hF (b + 1))
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    exact .of_forall (fun N => (freq_eq_zero_of_none
      (fun n hn => by have := (hbound n hn).2; exact not_lt.mpr (by linarith)) N).symm)
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (F (b + 1)) (F (a - 1)) := by
    rw [hlo, hhi]
    constructor <;> norm_num
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc' (by linarith : a - 1 ≤ b + 1)
    hcont.continuousOn hmid
  exact ⟨t, hval ▸ hF t⟩

end A071324.Density
