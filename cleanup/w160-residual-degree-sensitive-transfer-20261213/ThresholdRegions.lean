import PairSpread

namespace W160DegreeTransfer
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

def deficit (t w : V → ℝ) : ℝ := 1/2 - ∑ i, min (t i) (w i)

theorem deficit_nonneg (t w : V → ℝ) (hm : (∑ i, t i) = 1/2) :
    0 ≤ deficit t w := by
  unfold deficit
  exact sub_nonneg.mpr ((Finset.sum_le_sum fun i _ => min_le_left (t i) (w i)).trans hm.le)

theorem deficit_convex (t x y : V → ℝ) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    deficit t (fun i => a*x i + (1-a)*y i) ≤
      a*deficit t x + (1-a)*deficit t y := by
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha1
  have h (i : V) : a * min (t i) (x i) + (1-a)*min (t i) (y i) ≤
      min (t i) (a*x i + (1-a)*y i) := by
    apply le_min
    · have hx := mul_le_mul_of_nonneg_left (min_le_left (t i) (x i)) ha
      have hy := mul_le_mul_of_nonneg_left (min_le_left (t i) (y i)) hb
      linarith only [hx,hy]
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right (t i) (x i)) ha)
        (mul_le_mul_of_nonneg_left (min_le_right (t i) (y i)) hb)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  unfold deficit
  linarith only [hs]

theorem sparse_of_threshold (symm : ∀ i j, R i j ↔ R j i)
    (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (t w : V → ℝ) (M L a : ℝ) (ht : ∀ i, 0 ≤ t i) (hw : ∀ i, 0 ≤ w i)
    (hm : (∑ i, t i) = 1/2) (hn : (∑ i, w i) = 1)
    (hM : ∀ i, degree R t i ≤ M) (hL : ∀ i, 0 < t i → L ≤ degree R t i)
    (hS : L ≤ M) (ha : 0 ≤ a) (hda : deficit t w ≤ a)
    (budget : B R t t + 2*(M-L)*a + a^2 ≤ 1/25) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      B R s s ≤ 1/25 := by
  obtain ⟨s,hs,hsm,he⟩ := of_deficit_spread R symm triangle w t M L hw ht hn hm hM hL
  change B R s s ≤ B R t t + 2*(M-L)*deficit t w + (deficit t w)^2 at he
  have hd := deficit_nonneg t w hm
  have h1 := mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hda)
  have h2 := mul_nonneg (sub_nonneg.mpr hda) (show 0 ≤ a + deficit t w by linarith)
  exact ⟨s,hs,hsm,by nlinarith only [he,h1,h2,budget]⟩

theorem select_threshold (d e a b : ℝ) (U W : Prop)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hu : ¬ U → a = 0) (hv : ¬ W → b = 0)
    (hany : U ∨ W) (hs : d+e ≤ a+b) :
    (U ∧ d ≤ a) ∨ (W ∧ e ≤ b) := by
  classical
  by_cases hU : U
  · by_cases hda : d ≤ a
    · exact Or.inl ⟨hU,hda⟩
    · have heb : e ≤ b := by linarith [lt_of_not_ge hda]
      have hW : W := by
        by_contra hn
        have hzero := hv hn
        linarith [lt_of_not_ge hda]
      exact Or.inr ⟨hW,heb⟩
  · have hW : W := hany.resolve_left hU
    have ha := hu hU
    exact Or.inr ⟨hW,by linarith⟩

/-- A direct deficit-sum certificate is stronger than the L1 sufficient test. -/
theorem sparse_of_two_thresholds (symm : ∀ i j, R i j ↔ R j i)
    (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (u v w : V → ℝ) (Mu Lu Mv Lv a b : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hmu : (∑ i, u i) = 1/2) (hmv : (∑ i, v i) = 1/2) (hn : (∑ i, w i) = 1)
    (hMu : ∀ i, degree R u i ≤ Mu) (hLu : ∀ i, 0 < u i → Lu ≤ degree R u i)
    (hMv : ∀ i, degree R v i ≤ Mv) (hLv : ∀ i, 0 < v i → Lv ≤ degree R v i)
    (hSu : Lu ≤ Mu) (hSv : Lv ≤ Mv) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U W : Prop) (hU : U → B R u u + 2*(Mu-Lu)*a + a^2 ≤ 1/25)
    (hW : W → B R v v + 2*(Mv-Lv)*b + b^2 ≤ 1/25)
    (hU0 : ¬ U → a = 0) (hW0 : ¬ W → b = 0)
    (hany : U ∨ W) (budget : deficit u w + deficit v w ≤ a+b) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      B R s s ≤ 1/25 := by
  rcases select_threshold (deficit u w) (deficit v w) a b U W
      (deficit_nonneg u w hmu) (deficit_nonneg v w hmv) hU0 hW0 hany budget with h|h
  · exact sparse_of_threshold R symm triangle u w Mu Lu a hu hw hmu hn hMu hLu hSu ha h.2 (hU h.1)
  · exact sparse_of_threshold R symm triangle v w Mv Lv b hv hw hmv hn hMv hLv hSv hb h.2 (hW h.1)

theorem deficit_sum_segment (u v x y : V → ℝ) (a T : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : deficit u x + deficit v x ≤ T)
    (hy : deficit u y + deficit v y ≤ T) :
    deficit u (fun i => a*x i + (1-a)*y i) +
      deficit v (fun i => a*x i + (1-a)*y i) ≤ T := by
  have h1 := deficit_convex u x y a ha ha1
  have h2 := deficit_convex v x y a ha ha1
  have h3 := mul_le_mul_of_nonneg_left hx ha
  have h4 := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha1)
  linarith only [h1,h2,h3,h4]

end
end W160DegreeTransfer
