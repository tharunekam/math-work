import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundGhostLocality

variable {I R C : Type*} [Fintype I] {known : Set R}
variable {weight : R → C → ℝ} {pick : C → R}

/-- The known weights, and one cheapest unseen weight for each column. -/
noncomputable def reduced (weight : R → C → ℝ) (known : Set R) (pick : C → R)
    (r : R) (c : C) : ℝ := by
  classical
  exact if r ∈ known then weight r c else weight (pick c) c

theorem reduced_le (hmin : ∀ c r, r ∉ known → weight (pick c) c ≤ weight r c)
    (r : R) (c : C) : reduced weight known pick r c ≤ weight r c := by
  classical
  by_cases hr : r ∈ known
  · simp [reduced, hr]
  · simpa [reduced, hr] using hmin c r hr

/-- For a fixed matching with at most one unseen row, its reduced cost can be
realized exactly, without revealing the identities of further unobserved edges. -/
theorem realizeSingle (hsel : ∀ c, pick c ∉ known)
    (r : I ↪ R) (c : I ↪ C) (j : I)
    (h : ∀ a, a ≠ j → r a ∈ known) :
    ∃ r' : I ↪ R, (∀ a, a ≠ j → r' a = r a) ∧
      ∑ a, weight (r' a) (c a) = ∑ a, reduced weight known pick (r a) (c a) := by
  classical
  by_cases hj : r j ∈ known
  · refine ⟨r, fun _ _ => rfl, Finset.sum_congr rfl ?_⟩
    intro a _
    have ha : r a ∈ known := by
      by_cases e : a = j
      · simpa [e] using hj
      · exact h a e
    simp [reduced, ha]
  · let v : I → R := fun a => if a = j then pick (c j) else r a
    have hv : Function.Injective v := by
      intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · exact ha.trans hb.symm
      · exfalso
        have he : pick (c j) = r b := by simpa [v, ha, hb] using hab
        apply hsel (c j)
        rw [he]
        exact h b hb
      · exfalso
        have he : r a = pick (c j) := by simpa [v, ha, hb] using hab
        apply hsel (c j)
        rw [← he]
        exact h a ha
      · apply r.injective
        simpa [v, ha, hb] using hab
    let r' : I ↪ R := ⟨v, hv⟩
    refine ⟨r', ?_, Finset.sum_congr rfl ?_⟩
    · intro a ha
      simp [r', v, ha]
    · intro a _
      by_cases e : a = j
      · subst a
        simp [r', v, reduced, hj]
      · simp [r', v, reduced, e, h a e]

/-- Locality turns optimality of a fixed cost into a test involving only known
row costs and the value of the cheapest unseen edge in each column. -/
theorem optimalityCertificate (hsel : ∀ c, pick c ∉ known)
    (hmin : ∀ c r, r ∉ known → weight (pick c) c ≤ weight r c) (value : ℝ)
    (locality : (∃ (r : I ↪ R) (c : I ↪ C), ∑ a, weight (r a) (c a) < value) →
      ∃ (r : I ↪ R) (c : I ↪ C) (j : I),
        (∀ a, a ≠ j → r a ∈ known) ∧ ∑ a, weight (r a) (c a) < value) :
    (∀ (r : I ↪ R) (c : I ↪ C), value ≤ ∑ a, weight (r a) (c a)) ↔
      ∀ (r : I ↪ R) (c : I ↪ C) (j : I), (∀ a, a ≠ j → r a ∈ known) →
        value ≤ ∑ a, reduced weight known pick (r a) (c a) := by
  classical
  constructor
  · intro h r c j hs
    obtain ⟨r', _, hcost⟩ := realizeSingle (weight := weight) hsel r c j hs
    rw [← hcost]
    exact h r' c
  · intro h r c
    by_contra! hc
    obtain ⟨r', c', j, hs, hlt⟩ := locality ⟨r, c, hc⟩
    have hsum : ∑ a, reduced weight known pick (r' a) (c' a) ≤
        ∑ a, weight (r' a) (c' a) :=
      Finset.sum_le_sum fun a _ => reduced_le hmin _ _
    exact (not_lt_of_ge ((h r' c' j hs).trans hsum)) hlt

end WastlundGhostLocality
