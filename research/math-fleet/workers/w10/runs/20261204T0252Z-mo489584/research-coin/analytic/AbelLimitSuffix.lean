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
