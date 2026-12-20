import WeightedMantel
import W160Mask

namespace W160DegreeTransfer
open scoped BigOperators

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

theorem of_deficit_spread (symm : ∀ i j, R i j ↔ R j i)
    (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (w t : V → ℝ) (M L : ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (hn : (∑ i, w i) = 1) (hm : (∑ i, t i) = 1/2)
    (hM : ∀ i, degree R t i ≤ M) (hL : ∀ i, 0 < t i → L ≤ degree R t i) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      B R s s ≤ B R t t +
        2 * (M - L) * (1/2 - ∑ i, min (t i) (w i)) +
        (1/2 - ∑ i, min (t i) (w i))^2 := by
  let f : V → ℝ := fun i => min (t i) (w i)
  have hf : ∀ i, 0 ≤ f i := fun i => le_min (ht i) (hw i)
  have hft : ∀ i, f i ≤ t i := fun i => min_le_left _ _
  have hfw : ∀ i, f i ≤ w i := fun i => min_le_right _ _
  have hmf : (∑ i, f i) ≤ 1/2 :=
    (Finset.sum_le_sum fun i _ => hft i).trans hm.le
  obtain ⟨s, hs, hsum⟩ := W160RobustHalf.fill_half w f hf hfw hn hmf
  let a : V → ℝ := fun i => t i - f i
  let b : V → ℝ := fun i => s i - f i
  let d : ℝ := 1/2 - ∑ i, f i
  have ha : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (hft i)
  have hb : ∀ i, 0 ≤ b i := fun i => sub_nonneg.mpr (hs i).1
  have hma : (∑ i, a i) = d := by simp only [a, d, Finset.sum_sub_distrib, hm]
  have hmb : (∑ i, b i) = d := by simp only [b, d, Finset.sum_sub_distrib, hsum]
  have hLa : ∀ i, 0 < a i → L ≤ degree R t i := by
    intro i h
    have h' : 0 < t i := by
      change 0 < t i - f i at h
      linarith [hf i]
    exact hL i h'
  have h := reference_spread_triangle_free R symm triangle t a b M L d ha hb
    hma hmb hM hLa
  have heq : (fun i => t i - a i + b i) = s := by
    funext i
    dsimp only [a, b]
    ring
  rw [heq] at h
  exact ⟨s, fun i => ⟨(hf i).trans (hs i).1, (hs i).2⟩, hsum, h⟩

/- The pointwise combined-loss inequality is the same as the one in the
prior W160 PairNeighborhood.lean, pinned at e541182fa4d41a998b4c6fd904d984408073125b. -/
private theorem combined_loss (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * ((a - min a c) + (b - min b c)) ≤ |a + b - c| + (a + b - c) := by
  by_cases h1 : a ≤ c <;> by_cases h2 : b ≤ c
  · rw [min_eq_left h1, min_eq_left h2]
    linarith [neg_abs_le (a + b - c)]
  · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]
    linarith [le_abs_self (a + b - c)]
  · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]
    linarith [le_abs_self (a + b - c)]
  · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
    linarith [le_abs_self (a + b - c)]

/-- The reference-dependent pair bound needs no independence-mass condition
on the new capacity w. -/
theorem sparse_pair_spread (symm : ∀ i j, R i j ↔ R j i)
    (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (u v w : V → ℝ) (Mu Lu Mv Lv S r : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hmu : (∑ i, u i) = 1/2) (hmv : (∑ i, v i) = 1/2)
    (hn : (∑ i, w i) = 1)
    (hMu : ∀ i, degree R u i ≤ Mu) (hLu : ∀ i, 0 < u i → Lu ≤ degree R u i)
    (hMv : ∀ i, degree R v i ≤ Mv) (hLv : ∀ i, 0 < v i → Lv ≤ degree R v i)
    (hSu : Mu - Lu ≤ S) (hSv : Mv - Lv ≤ S) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (ball : (∑ i, |u i + v i - w i|) ≤ r)
    (budget : B R u u + B R v v + S*r + r^2/4 ≤ 2/25) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      B R s s ≤ 1/25 := by
  let d₁ : ℝ := 1/2 - ∑ i, min (u i) (w i)
  let d₂ : ℝ := 1/2 - ∑ i, min (v i) (w i)
  have hd₁ : 0 ≤ d₁ := by
    apply sub_nonneg.mpr
    exact (Finset.sum_le_sum fun i _ => min_le_left (u i) (w i)).trans hmu.le
  have hd₂ : 0 ≤ d₂ := by
    apply sub_nonneg.mpr
    exact (Finset.sum_le_sum fun i _ => min_le_left (v i) (w i)).trans hmv.le
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => combined_loss (u i) (v i) (w i) (hu i) (hv i) (hw i))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hmu, hmv, hn] at h
  have hD : d₁ + d₂ ≤ r/2 := by
    dsimp only [d₁, d₂]
    linarith only [h, ball]
  obtain ⟨s, hs, hsm, hse⟩ := of_deficit_spread R symm triangle w u Mu Lu hw hu hn hmu hMu hLu
  obtain ⟨t, ht, htm, hte⟩ := of_deficit_spread R symm triangle w v Mv Lv hw hv hn hmv hMv hLv
  change B R s s ≤ B R u u + 2*(Mu-Lu)*d₁ + d₁^2 at hse
  change B R t t ≤ B R v v + 2*(Mv-Lv)*d₂ + d₂^2 at hte
  have h1 := mul_le_mul_of_nonneg_right hSu hd₁
  have h2 := mul_le_mul_of_nonneg_right hSv hd₂
  have h3 := mul_le_mul_of_nonneg_left hD hS
  have h4 := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ r/2 + d₁ + d₂ by linarith)
  have h5 := mul_nonneg hd₁ hd₂
  have hsparse : B R s s + B R t t ≤ 2/25 := by
    nlinarith only [hse, hte, h1, h2, h3, h4, h5, budget]
  by_cases hsmall : B R s s ≤ 1/25
  · exact ⟨s, hs, hsm, hsmall⟩
  · exact ⟨t, ht, htm, by linarith only [hsparse, lt_of_not_ge hsmall]⟩

end W160DegreeTransfer

namespace W160VegaSpread
open W160VegaRounding
open W160DegreeTransfer
open scoped BigOperators

theorem symmetric : ∀ i j : V, adj i j ↔ adj j i := by decide +kernel

theorem triangle_free : ∀ i j k : V, adj i j → adj i k → ¬ adj j k := by decide +kernel

theorem sparse_mask_of_pair_spread (u v w : V → ℝ) (Mu Lu Mv Lv S r : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hmu : (∑ i, u i) = 1/2) (hmv : (∑ i, v i) = 1/2)
    (hn : (∑ i, w i) = 1)
    (hMu : ∀ i, degree adj u i ≤ Mu) (hLu : ∀ i, 0 < u i → Lu ≤ degree adj u i)
    (hMv : ∀ i, degree adj v i ≤ Mv) (hLv : ∀ i, 0 < v i → Lv ≤ degree adj v i)
    (hSu : Mu - Lu ≤ S) (hSv : Mv - Lv ≤ S) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (ball : (∑ i, |u i + v i - w i|) ≤ r)
    (budget : energy u + energy v + S*r + r^2/4 ≤ 2/25) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ z ∈ I, w z) ≤ 1/2 ∧
      1/2 - (∑ z ∈ I, w z) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  obtain ⟨s, hs, hsm, he⟩ := sparse_pair_spread adj symmetric triangle_free
    u v w Mu Lu Mv Lv S r hu hv hw hmu hmv hn hMu hLu hMv hLv hSu hSv hS hr ball budget
  apply mask_of_half w s hs hsm
  change energy s ≤ 1/25 at he
  linarith only [he]

end W160VegaSpread
