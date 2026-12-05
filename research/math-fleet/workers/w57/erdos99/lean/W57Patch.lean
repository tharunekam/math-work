import OMAReductions.R_Erdos99_erdos_99_R2

open Set Metric EuclideanGeometry

namespace W57.Patch

/-- Every separated competitor whose pairwise distances are all strictly
below the optimal diameter has fewer points, even if its minimum distance
is strictly above one and its cardinality differs from the minimizer's. -/
theorem smaller_card {A B : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun S : Finset ℝ² => diam (S : Set ℝ²))
      {S : Finset ℝ² | S.card = A.card ∧ Erdos99.HasMinDist1 S} A)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hsmall : ∀ p ∈ B, ∀ q ∈ B, dist p q < diam (A : Set ℝ²)) :
    B.card < A.card := by
  classical
  by_contra! hcard
  obtain ⟨T, hsub, hT⟩ := Finset.exists_subset_card_eq hcard
  let e : A ≃ T := Finset.equivOfCardEq hT.symm
  let f : ℝ² → ℝ² := fun p => if hp : p ∈ A then (e ⟨p, hp⟩ : ℝ²) else p
  have hf (p : ℝ²) (hp : p ∈ A) : f p = (e ⟨p, hp⟩ : ℝ²) := by simp [f, hp]
  have hm (p : ℝ²) (hp : p ∈ A) : f p ∈ B := by
    rw [hf p hp]
    exact hsub (e ⟨p, hp⟩).property
  apply OMA.R_Erdos99_erdos_99_R2.no_separated_improvement hA hmin f
    _ (fun p hp q hq => hsmall _ (hm p hp) _ (hm q hq))
  intro p hp q hq hpq
  apply hsep _ (hm p hp) _ (hm q hq)
  rw [hf p hp, hf q hq]
  exact fun heq => hpq (congrArg Subtype.val (e.injective (Subtype.ext heq)))

/-- Keep the old sites that do not conflict with any of the proposed sites.
Here a conflict means a separation strictly below one. -/
noncomputable def retained (S Q : Finset ℝ²) : Finset ℝ² := by
  classical
  exact S.filter (fun p => ∀ q ∈ Q, 1 ≤ dist p q)

/-- After old diameter pairs have been hit, every separated collection of
new sites in the strict diameter lens must lose enough old neighbors to
prevent a replacement of equal cardinality. Quantifying over subsets of
the new sites gives the full family of neighborhood deficit inequalities. -/
theorem exchange_capacity {A S Q : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun T : Finset ℝ² => diam (T : Set ℝ²))
      {T : Finset ℝ² | T.card = A.card ∧ Erdos99.HasMinDist1 T} A)
    (hsub : S ⊆ A)
    (hSS : ∀ p ∈ S, ∀ q ∈ S, dist p q < diam (A : Set ℝ²))
    (hQQ : ∀ p ∈ Q, ∀ q ∈ Q, dist p q < diam (A : Set ℝ²))
    (hSQ : ∀ p ∈ S, ∀ q ∈ Q, dist p q < diam (A : Set ℝ²))
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 1 ≤ dist p q) :
    (retained S Q).card + Q.card < A.card := by
  classical
  let R := retained S Q
  have hR {p : ℝ²} (hp : p ∈ R) : p ∈ S ∧ ∀ q ∈ Q, 1 ≤ dist p q :=
    Finset.mem_filter.mp hp
  have hdis : Disjoint R Q := Finset.disjoint_left.mpr (by
    intro p hp hq
    have bad : (1 : ℝ) ≤ 0 := by simpa using (hR hp).2 p hq
    linarith)
  rw [← Finset.card_union_of_disjoint hdis]
  apply smaller_card hA hmin
  · intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact hA.1 _ (hsub (hR hp).1) _ (hsub (hR hq).1) hne
    · exact (hR hp).2 q hq
    · simpa only [dist_comm q p] using (hR hq).2 p hp
    · exact hsep p hp q hq hne
  · intro p hp q hq
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact hSS p (hR hp).1 q (hR hq).1
    · exact hSQ p (hR hp).1 q hq
    · simpa only [dist_comm q p] using hSQ q (hR hq).1 p hp
    · exact hQQ p hp q hq

end W57.Patch

#print axioms W57.Patch.smaller_card
#print axioms W57.Patch.exchange_capacity
