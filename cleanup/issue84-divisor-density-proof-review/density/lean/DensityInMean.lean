import FiniteBandCells

/-! Strict threshold densities from periodic approximants outside sets of small frequency. -/

namespace A382837Density

open Filter A071324.Density
open scoped Topology

/-- The true sequence has arbitrarily little upper frequency in a narrow open band at t. -/
def SmallAt (f : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N in atTop, freq (fun n => |f n - t| < δ) N < ε

/-- Periodic approximation in natural-density measure on positive integers. -/
def PeriodicApproxInDensity (f : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (g : ℕ → ℝ), 0 < q ∧ Function.Periodic g q ∧
      ∀ᶠ N in atTop, freq (fun n => δ ≤ |f n - g n|) N < ε

theorem threshold_error_le (f g : ℕ → ℝ) (t δ : ℝ) (N : ℕ) :
    |freq (fun n => t < f n) N - freq (fun n => t < g n) N| ≤
      freq (fun n => |f n - t| < δ) N + freq (fun n => δ ≤ |f n - g n|) N := by
  let B : ℕ → Prop := fun n => |f n - t| < δ
  let E : ℕ → Prop := fun n => δ ≤ |f n - g n|
  refine le_trans (b := freq (fun n => B n ∨ E n) N) ?_
    (freq_cover (fun n => B n ∨ E n) B E N (fun _ _ h => h))
  apply freq_disagreement
  · intro n _ hf
    by_cases hg : t < g n
    · exact Or.inl hg
    · right
      by_cases bad : E n
      · exact Or.inr bad
      · have h := abs_lt.mp (lt_of_not_ge bad : |f n - g n| < δ)
        exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · intro n _ hg
    by_cases hf : t < f n
    · exact Or.inl hf
    · right
      by_cases bad : E n
      · exact Or.inr bad
      · have h := abs_lt.mp (lt_of_not_ge bad : |f n - g n| < δ)
        exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem density_of_periodicApproxInDensity (f : ℕ → ℝ) (ha : PeriodicApproxInDensity f)
    (t : ℝ) (hs : SmallAt f t) :
    ∃ d : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 d) := by
  have hc : CauchySeq (freq (fun n => t < f n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hband⟩ := hs (ε/8) (by positivity)
    obtain ⟨q, g, hq, hg, hbad⟩ := ha δ hδ (ε/8) (by positivity)
    let P : ℕ → Prop := fun n => t < g n
    have hP : Function.Periodic P q := by
      intro n
      change (t < g (n+q)) = (t < g n)
      rw [hg n]
    have hmean := Metric.tendsto_nhds.mp (tendsto_freq_periodic hq hP) (ε/8) (by positivity)
    have hnear : ∀ᶠ N in atTop, |freq (fun n => t < f n) N - periodMean P q| < ε/2 := by
      filter_upwards [hband, hbad, hmean] with N hB hE hM
      rw [Real.dist_eq] at hM
      change |freq (fun n => t < g n) N - periodMean P q| < ε/8 at hM
      have h1 := abs_le.mp (threshold_error_le f g t δ N)
      have h2 := abs_lt.mp hM
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, ?_⟩
    intro m hm n hn
    have h1 := abs_lt.mp (hN m hm)
    have h2 := abs_lt.mp (hN n hn)
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨_, hc.tendsto_limUnder⟩

end A382837Density
