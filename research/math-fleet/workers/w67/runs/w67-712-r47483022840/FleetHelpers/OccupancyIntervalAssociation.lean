import FleetHelpers.OccupancySharedClock

open scoped BigOperators

namespace FleetHelpers.OccupancyIntervalAssociation

open FleetHelpers.OccupancySharedClock

noncomputable def clockProduct {ι : Type*} : List (ι → ℝ) → ι → ℝ
  | [], _ => 1
  | f :: fs, x => f x * clockProduct fs x

noncomputable def clockMean {ι : Type*} (s : Finset ι) (w f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * f i

noncomputable def meanProduct {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    List (ι → ℝ) → ℝ
  | [] => 1
  | f :: fs => clockMean s w f * meanProduct s w fs

theorem clockProduct_nonneg {ι : Type*} (fs : List (ι → ℝ)) :
    (∀ f ∈ fs, ∀ x, 0 ≤ f x) → ∀ x, 0 ≤ clockProduct fs x := by
  induction fs with
  | nil =>
    intro _ x
    simp [clockProduct]
  | cons f fs ih =>
    intro h x
    exact mul_nonneg (h f (by simp) x)
      (ih (by intro g hg; exact h g (List.mem_cons_of_mem f hg)) x)

theorem clockProduct_mono {ι : Type*} [LinearOrder ι] (fs : List (ι → ℝ)) :
    (∀ f ∈ fs, ∀ x, 0 ≤ f x) →
    (∀ f ∈ fs, Monotone f) → Monotone (clockProduct fs) := by
  induction fs with
  | nil =>
    intro _ _ x y _
    simp [clockProduct]
  | cons f fs ih =>
    intro hn hm x y hxy
    have hn' : ∀ g ∈ fs, ∀ z, 0 ≤ g z := by
      intro g hg z
      exact hn g (List.mem_cons_of_mem f hg) z
    have hm' : ∀ g ∈ fs, Monotone g := by
      intro g hg
      exact hm g (List.mem_cons_of_mem f hg)
    exact mul_le_mul (hm f (by simp) hxy) (ih hn' hm' hxy)
      (clockProduct_nonneg fs hn' x) (hn f (by simp) y)

theorem clockMean_nonneg {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ clockMean s w f := by
  unfold clockMean
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i)

/-- Finite family association for nonnegative increasing functions of a
single ordered clock, allowing repeated functions and arbitrary normalized
nonnegative weights. This is the discrete interval association bridge. -/
theorem family_association {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : (∑ i ∈ s, w i) = 1)
    (fs : List (ι → ℝ)) :
    (∀ f ∈ fs, ∀ x, 0 ≤ f x) →
    (∀ f ∈ fs, Monotone f) →
    meanProduct s w fs ≤ clockMean s w (clockProduct fs) := by
  induction fs with
  | nil =>
    intro _ _
    simp [meanProduct, clockMean, clockProduct, hn]
  | cons f fs ih =>
    intro hnon hmono
    have hnon' : ∀ g ∈ fs, ∀ x, 0 ≤ g x := by
      intro g hg x
      exact hnon g (List.mem_cons_of_mem f hg) x
    have hmono' : ∀ g ∈ fs, Monotone g := by
      intro g hg
      exact hmono g (List.mem_cons_of_mem f hg)
    have hf := clockMean_nonneg s w f hw (hnon f (by simp))
    have hpair := monotone_weighted_association s w f (clockProduct fs)
      hw hn (hmono f (by simp)) (clockProduct_mono fs hnon' hmono')
    calc
      meanProduct s w (f :: fs) =
          clockMean s w f * meanProduct s w fs := rfl
      _ ≤ clockMean s w f * clockMean s w (clockProduct fs) :=
        mul_le_mul_of_nonneg_left (ih hnon' hmono') hf
      _ ≤ clockMean s w (clockProduct (f :: fs)) := by
        simpa only [clockMean, clockProduct, mul_assoc] using hpair

end FleetHelpers.OccupancyIntervalAssociation
