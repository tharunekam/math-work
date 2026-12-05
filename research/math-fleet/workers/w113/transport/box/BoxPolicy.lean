import BoxEndpoint

open scoped BigOperators
open Finset

namespace VegaBox

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The full set, pivot and desired mass determine every coordinate of this selector. -/
noncomputable def policy (w : V → ℝ) (m : ℝ) (p : V) (F : Finset V) (i : V) : ℝ :=
  if i = p then m - ∑ j ∈ F, w j else if i ∈ F then w i else 0

/-- Every box endpoint has a full-set and pivot representation, including integral endpoints
and zero capacities. The chosen full vertices all have strictly positive capacities. -/
theorem endpoint_realization [Nonempty V] (w t : V → ℝ) (m : ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ w i) (hm : (∑ i, t i) = m)
    (hfrac : (fractional w t).card ≤ 1) :
    ∃ (p : V) (F : Finset V), p ∉ F ∧ (∀ i ∈ F, 0 < w i) ∧
      (0 ≤ m - ∑ j ∈ F, w j) ∧ (m - ∑ j ∈ F, w j ≤ w p) ∧ t = policy w m p F := by
  obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.mp hfrac
  let F := Finset.univ.filter fun i : V => i ≠ p ∧ 0 < t i
  have hpF : p ∉ F := by simp [F]
  have hfull (i : V) (hi : i ∈ F) : t i = w i := by
    have hi' : i ≠ p ∧ 0 < t i := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hstrict : t i < w i := lt_of_le_of_ne (ht i).2 hne
    have hmem : i ∈ fractional w t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.2,hstrict⟩
    exact hi'.1 (Finset.mem_singleton.mp (hp hmem))
  have hzero (i : V) (hip : i ≠ p) (hi : i ∉ F) : t i = 0 := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hip,lt_of_le_of_ne (ht i).1 (Ne.symm h)⟩)
  have total : m = t p + ∑ i ∈ F, w i := by
    calc
      m = ∑ i, t i := hm.symm
      _ = ∑ i ∈ insert p F, t i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hi' : i ≠ p ∧ i ∉ F := by simpa only [Finset.mem_insert,not_or] using hi
        exact hzero i hi'.1 hi'.2
      _ = t p + ∑ i ∈ F, t i := Finset.sum_insert hpF
      _ = t p + ∑ i ∈ F, w i := congrArg (fun v : ℝ => t p + v) (Finset.sum_congr rfl hfull)
  have pivot : t p = m - ∑ i ∈ F, w i := by linarith
  refine ⟨p,F,hpF,?_,?_,?_,?_⟩
  · intro i hi
    have hpos : 0 < t i := (Finset.mem_filter.mp hi).2.2
    exact hpos.trans_le (ht i).2
  · rw [← pivot]
    exact (ht p).1
  · rw [← pivot]
    exact (ht p).2
  · funext i
    by_cases hip : i = p
    · subst i
      simpa only [policy,ite_true] using pivot
    · by_cases hi : i ∈ F
      · simpa only [policy,if_neg hip,if_pos hi] using hfull i hi
      · simpa only [policy,if_neg hip,if_neg hi] using hzero i hip hi

/-- In any nonempty finite simple graph, the explicit policies searched by a
full-set/pivot enumeration suffice at arbitrary prescribed mass. -/
theorem exists_policy_no_larger [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (m : ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ w i) (hm : (∑ i,s i) = m) :
    ∃ (p : V) (F : Finset V), p ∉ F ∧ (∀ i ∈ F, 0 < w i) ∧
      (0 ≤ m - ∑ i ∈ F, w i) ∧ (m - ∑ i ∈ F, w i ≤ w p) ∧
      (∀ i, 0 ≤ policy w m p F i ∧ policy w m p F i ≤ w i) ∧
      (∑ i, policy w m p F i) = m ∧ orderedEnergy G (policy w m p F) ≤ orderedEnergy G s := by
  obtain ⟨t,ht,htm,he,hf⟩ := exists_endpoint G w s hs
  have tm : (∑ i,t i) = m := htm.trans hm
  obtain ⟨p,F,hp,hpos,h0,hcap,hspec⟩ := endpoint_realization w t m ht tm hf
  refine ⟨p,F,hp,hpos,h0,hcap,?_⟩
  rw [← hspec]
  exact ⟨ht,tm,he⟩

end VegaBox

#print axioms VegaBox.endpoint_realization
#print axioms VegaBox.exists_policy_no_larger
