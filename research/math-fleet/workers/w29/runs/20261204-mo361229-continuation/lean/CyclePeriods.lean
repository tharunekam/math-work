import FrobeniusCounts

namespace ProfiniteDomain.FrobeniusCounts

open Filter

/-- Fixed geometric components when every orbit length is at most B, including
degree zero. The upper bound makes the period independent of the input degree. -/
def boundedFixedCount (B : ℕ) (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ f ∈ Finset.range (B + 1), if f ∣ n then f * c f else 0

theorem boundedFixedCount_periodic (B : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    boundedFixedCount B c (n + B.factorial) = boundedFixedCount B c n := by
  unfold boundedFixedCount
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hz : f = 0
  · subst f
    simp
  · have hle : f ≤ B := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hf
    have hfac := Nat.dvd_factorial (Nat.pos_of_ne_zero hz) hle
    have equiv : f ∣ n + B.factorial ↔ f ∣ n := by
      first | exact Nat.dvd_add_iff_left hfac | exact Nat.dvd_add_iff_right hfac
            | exact dvd_add_left hfac | exact dvd_add_right hfac
    simp only [equiv]

theorem boundedFixedCount_eq (B : ℕ) (c : ℕ → ℕ) (support : ∀ f, B < f → c f = 0)
    (n : ℕ) (hn : 0 < n) : boundedFixedCount B c n = fixedCount c n := by
  unfold boundedFixedCount fixedCount
  rcases le_total n B with h | h
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro f _ hf
    have hgt : n < f := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hf
    have hnd : ¬ f ∣ n := fun hd => (Nat.not_le_of_gt hgt) (Nat.le_of_dvd hn hd)
    simp [hnd]
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro f _ hf
    have hgt : B < f := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hf
    simp [support f hgt]

/-- Common finite-field point counts and eventual half-unit Lang–Weil errors recover
each ordinary top-component count grouped by its geometric Frobenius orbit length. -/
theorem componentMultiplicities_eq_of_half_errors (B : ℕ) (c d : ℕ → ℕ) (z : ℕ → ℝ)
    (hc : ∀ f, B < f → c f = 0) (hd : ∀ f, B < f → d f = 0)
    (ec : ∀ᶠ n in atTop, |(boundedFixedCount B c n : ℝ) - z n| < 1 / 2)
    (ed : ∀ᶠ n in atTop, |(boundedFixedCount B d n : ℝ) - z n| < 1 / 2) :
    ∀ n, 0 < n → c n = d n := by
  have heq := periodic_leading_eq _ _ z B.factorial (Nat.factorial_pos B)
    (boundedFixedCount_periodic B c) (boundedFixedCount_periodic B d) ec ed
  apply multiplicities_eq c d
  intro n hn
  exact (boundedFixedCount_eq B c hc n hn).symm.trans
    ((congrFun heq n).trans (boundedFixedCount_eq B d hd n hn))

end ProfiniteDomain.FrobeniusCounts
