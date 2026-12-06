import StabilityReconstruction

/-! # A canonical integer count for the missing-pair parameter -/

open scoped BigOperators

namespace W872UnorderedMissingPairs

open W34Difference W872StabilityReconstruction

/-- Count each missing pair once, at its smaller integer endpoint. -/
noncomputable def unorderedCount (A : Finset ℕ) (B : Finset ℤ) : ℕ := by
  classical
  exact ∑ x ∈ B, (B.filter (fun y => x < y ∧ bad A x y)).card

theorem degreeSum_eq_twice_unordered {A : Finset ℕ} (hA : A.Nonempty) (B : Finset ℤ) :
    degreeSum A B = 2 * unorderedCount A B := by
  classical
  let w (x y : ℤ) : ℕ := if x < y ∧ bad A x y then 1 else 0
  have hsym (x y : ℤ) : bad A x y ↔ bad A y x :=
    not_congr (W872AnchorCoverCount.difference_mem_swap (A := A) (x := x) (y := y))
  obtain ⟨a, ha⟩ := hA
  have hirr (x : ℤ) : ¬ bad A x x := by
    intro h
    exact h (mem_differenceSet.mpr ⟨a, ha, a, ha, by omega⟩)
  have split (x y : ℤ) : (if bad A x y then 1 else 0 : ℕ) = w x y + w y x := by
    by_cases h : bad A x y
    · have hs := (hsym x y).mp h
      have hne : x ≠ y := by rintro rfl; exact hirr x h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [w, h, hs, hlt, not_lt_of_ge hlt.le]
      · simp [w, h, hs, hgt, not_lt_of_ge hgt.le]
    · have hs : ¬ bad A y x := fun hy => h ((hsym x y).mpr hy)
      simp [w, h, hs]
  have count (p : ℤ → Prop) [DecidablePred p] :
      (B.filter p).card = ∑ y ∈ B, (if p y then 1 else 0 : ℕ) := by
    calc
      (B.filter p).card = ∑ _y ∈ B.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have hd : degreeSum A B = ∑ x ∈ B, ∑ y ∈ B, (w x y + w y x) := by
    unfold degreeSum
    apply Finset.sum_congr rfl
    intro x _
    rw [count]
    apply Finset.sum_congr rfl
    intro y _
    exact split x y
  have hu : unorderedCount A B = ∑ x ∈ B, ∑ y ∈ B, w x y := by
    unfold unorderedCount
    apply Finset.sum_congr rfl
    intro x _
    exact count (fun y => x < y ∧ bad A x y)
  have hswap : (∑ x ∈ B, ∑ y ∈ B, w y x) = ∑ x ∈ B, ∑ y ∈ B, w x y := Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at hd
  rw [hswap, ← hu] at hd
  omega

/-- The parameter in the reconstruction bound equals the integer number
of missing unordered pairs, viewed as a real number. -/
theorem missingPairs_eq_unordered {A : Finset ℕ} (hA : A.Nonempty) (B : Finset ℤ) :
    missingPairs A B = (unorderedCount A B : ℝ) := by
  unfold missingPairs
  rw [degreeSum_eq_twice_unordered hA]
  push_cast <;> ring

end W872UnorderedMissingPairs
