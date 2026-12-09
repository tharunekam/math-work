import DensityMedian

/-! A finite-density argument that turns a uniformly positive exclusion on large bands
into vanishing upper frequency at every level. -/

open Filter
open scoped Topology

namespace A071324.Density

theorem freq_mono_positive {P Q : ℕ → Prop}
    (h : ∀ n, 0 < n → P n → Q n) (N : ℕ) : freq P N ≤ freq Q N := by
  classical
  have hc : tally P N ≤ tally Q N := by
    unfold tally
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hP⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, h n (Finset.mem_Icc.mp hn).1 hP⟩
  unfold freq
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem freq_add_disjoint_le {P Q R : ℕ → Prop}
    (hp : ∀ n, 0 < n → P n → R n) (hq : ∀ n, 0 < n → Q n → R n)
    (hd : ∀ n, 0 < n → P n → Q n → False) (N : ℕ) :
    freq P N + freq Q N ≤ freq R N := by
  classical
  let s : Finset ℕ := Finset.Icc 1 N
  have hdisj : Disjoint (s.filter P) (s.filter Q) := by
    apply Finset.disjoint_left.mpr
    intro n hP hQ
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hP
    exact hd n (Finset.mem_Icc.mp hs).1 hn (Finset.mem_filter.mp hQ).2
  have hsub : s.filter P ∪ s.filter Q ⊆ s.filter R := by
    intro n hn
    rcases Finset.mem_union.mp hn with hP | hQ
    · obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_filter.mpr ⟨hs, hp n (Finset.mem_Icc.mp hs).1 hm⟩
    · obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨hs, hq n (Finset.mem_Icc.mp hs).1 hm⟩
  have hc : tally P N + tally Q N ≤ tally R N := by
    change (s.filter P).card + (s.filter Q).card ≤ (s.filter R).card
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

private theorem exists_below_of_fixed_drop (d : ℕ → ℝ) (ε c : ℝ) (hc : 0 < c)
    (step : ∀ i, ε ≤ d i → ∃ j, d j ≤ d i - c) : ∃ i, d i < ε := by
  by_contra! hall
  have steps : ∀ m : ℕ, ∃ i, d i ≤ d 0 - (m : ℝ) * c := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := step i (hall i)
      refine ⟨j, ?_⟩
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((d 0 - ε) / c)
  have hm' := (div_lt_iff₀ hc).mp hm
  obtain ⟨i, hi⟩ := steps m
  linarith [hall i]

/-- Every sufficiently large candidate band has a quantifiably sized subfamily away
from the level t. The size bound c is uniform in i; the gap δ may depend on i. -/
def BandExclusion (f : ℕ → ℝ) (B : ℝ → ℕ → ℕ → Prop) (d : ℝ → ℕ → ℝ) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, ε ≤ d t i →
    ∃ (E : ℕ → Prop) (e δ : ℝ), c ≤ e ∧ 0 < δ ∧
      Tendsto (freq E) atTop (𝓝 e) ∧
      ∀ n, 0 < n → E n → B t i n ∧ δ ≤ |f n - t|

theorem smallBands_of_bandExclusion
    (f : ℕ → ℝ) (B : ℝ → ℕ → ℕ → Prop) (d : ℝ → ℕ → ℝ)
    (hd : ∀ t i, Tendsto (freq (B t i)) atTop (𝓝 (d t i)))
    (hinner : ∀ t i, ∃ δ : ℝ, 0 < δ ∧ ∀ n, 0 < n → |f n - t| < δ → B t i n)
    (houter : ∀ t (δ : ℝ), 0 < δ → ∃ i, ∀ n, 0 < n → B t i n → |f n - t| < δ)
    (hx : BandExclusion f B d) : SmallBands f := by
  intro t ε hε
  obtain ⟨c, hc, hremove⟩ := hx t ε hε
  have hstep : ∀ i, ε ≤ d t i → ∃ j, d t j ≤ d t i - c := by
    intro i hi
    obtain ⟨E, e, δ, hce, hδ, hE, hsep⟩ := hremove i hi
    obtain ⟨ρ, hρ, hin⟩ := hinner t i
    obtain ⟨j, hj⟩ := houter t (min δ ρ) (lt_min hδ hρ)
    have h1 : ∀ n, 0 < n → B t j n → B t i n := by
      intro n hn hB
      exact hin n hn ((hj n hn hB).trans_le (min_le_right _ _))
    have h2 : ∀ n, 0 < n → B t j n → E n → False := by
      intro n hn hB hEn
      exact (not_lt_of_ge (hsep n hn hEn).2) ((hj n hn hB).trans_le (min_le_left _ _))
    have hlim : Tendsto
        (fun N => freq (B t j) N + freq E N - freq (B t i) N)
        atTop (𝓝 (d t j + e - d t i)) := ((hd t j).add hE).sub (hd t i)
    have hle : d t j + e - d t i ≤ 0 := by
      apply le_of_tendsto hlim
      exact .of_forall (fun N => sub_nonpos.mpr (freq_add_disjoint_le h1
        (fun n hn hEn => (hsep n hn hEn).1) h2 N))
    exact ⟨j, by linarith⟩
  obtain ⟨i, hi⟩ := exists_below_of_fixed_drop (d t) ε c hc hstep
  obtain ⟨δ, hδ, hin⟩ := hinner t i
  refine ⟨δ, hδ, ?_⟩
  have hev := Metric.tendsto_nhds.mp (hd t i) (ε - d t i) (by linarith)
  filter_upwards [hev] with N hN
  rw [Real.dist_eq] at hN
  have hlt := (abs_lt.mp hN).2
  exact (freq_mono_positive hin N).trans_lt (by linarith)

def cutoffBand (g : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (t : ℝ) (i n : ℕ) : Prop :=
  |g i n - t| ≤ 2 * r i

/-- For a concrete arithmetic application, prove uniform approximation and the finite
shell exclusion. No assumption about the distribution of the limiting values is used. -/
theorem smallBands_of_periodic_cutoff_exclusion
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (q : ℕ → ℕ)
    (hr : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) (hq : ∀ i, 0 < q i)
    (hper : ∀ i, Function.Periodic (g i) (q i))
    (hclose : ∀ i n, 0 < n → |f n - g i n| ≤ r i)
    (hx : BandExclusion f (cutoffBand g r)
      (fun t i => periodMean (cutoffBand g r t i) (q i))) : SmallBands f := by
  refine smallBands_of_bandExclusion f (cutoffBand g r)
    (fun t i => periodMean (cutoffBand g r t i) (q i)) ?_ ?_ ?_ hx
  · intro t i
    apply tendsto_freq_periodic (hq i)
    intro n
    simp only [cutoffBand, hper i n]
  · intro t i
    refine ⟨r i, hr i, ?_⟩
    intro n hn hf
    have h1 := (abs_le.mp (hclose i n hn)).1
    have h2 := (abs_le.mp (hclose i n hn)).2
    have h3 := (abs_lt.mp hf).1
    have h4 := (abs_lt.mp hf).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t δ hδ
    have hsmall := Metric.tendsto_nhds.mp hrlim (δ / 4) (by positivity)
    obtain ⟨i, hi⟩ := eventually_atTop.mp hsmall
    have hi' := hi i le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr i)] at hi'
    refine ⟨i, ?_⟩
    intro n hn hB
    have h1 := (abs_le.mp (hclose i n hn)).1
    have h2 := (abs_le.mp (hclose i n hn)).2
    have h3 := (abs_le.mp hB).1
    have h4 := (abs_le.mp hB).2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end A071324.Density
