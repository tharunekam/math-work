import Minima
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Boundary values for the natural-number definitions registered for OEIS A354457.
The OEIS entry has offset 2. This supplement uses the accepted square-balancing
proof and the attained-minimum certificates archived in math-work PR #267.
-/

namespace A354457Endpoints

open OMA.S_oeis_a354457 (a b)
open W68.A354457 (commonProducts squareMinimum_attained squareMinimum_bounds)

/-- Both zero-element sets are empty and have product one. -/
theorem a_zero : a 0 = 1 := by
  have hs : commonProducts 0 = ({1} : Set ℕ) := by
    ext m
    constructor
    · rintro ⟨S, T, _, _, _, hS, _, hp, _⟩
      have hS' : S = ∅ := Finset.card_eq_zero.mp hS
      have hm : m = 1 := by simpa only [hS', Finset.prod_empty] using hp.symm
      exact hm
    · intro hm
      have hm' : m = 1 := hm
      subst m
      exact ⟨∅, ∅, by simp⟩
  change sInf (commonProducts 0) = 1
  simp [hs]

theorem b_zero : b 0 = 1 := by
  have hp := (squareMinimum_bounds 0).1
  have hle : b 0 ≤ 1 := by simpa using (squareMinimum_bounds 0).2
  omega

/-- Equal singleton products would force the singletons to meet. -/
theorem a_one : a 1 = 0 := by
  have hs : commonProducts 1 = ∅ := by
    ext m
    constructor
    · rintro ⟨S, T, _, _, hd, hS, hT, hSm, hTm⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hT
      have hx : x = m := by simpa using hSm
      have hy : y = m := by simpa using hTm
      exact (Finset.disjoint_left.mp hd) (Finset.mem_singleton_self x)
        (Finset.mem_singleton.mpr (hx.trans hy.symm))
    · simp
  change sInf (commonProducts 1) = 0
  rw [hs, Nat.sInf_empty]

/-- Two distinct positive integers cannot have product one. The factorial
witness gives the upper bound two, realized by the square factors 1 and 4. -/
theorem b_one : b 1 = 2 := by
  have hp := (squareMinimum_bounds 1).1
  have hle : b 1 ≤ 2 := by simpa using (squareMinimum_bounds 1).2
  have hne : b 1 ≠ 1 := by
    intro h
    obtain ⟨U, hz, hc, hprod⟩ := squareMinimum_attained 1
    have hprod' : U.prod id = 1 := by simpa [h] using hprod
    have hsub : U ⊆ ({1} : Finset ℕ) := by
      intro i hi
      have hd : i ∣ U.prod id := Finset.dvd_prod_of_mem id hi
      rw [hprod'] at hd
      have hi_le := Nat.le_of_dvd (by decide : 0 < 1) hd
      have hi_ne : i ≠ 0 := fun he => hz (he ▸ hi)
      exact Finset.mem_singleton.mpr (by omega)
    have hsmall := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hsmall
    omega
  omega

/-- The registered natural-valued definitions agree at exactly these indices. -/
theorem eq_iff_ne_one (n : ℕ) : a n = b n ↔ n ≠ 1 := by
  constructor
  · intro h hn
    subst n
    rw [a_one, b_one] at h
    omega
  · intro h
    by_cases hz : n = 0
    · subst n
      rw [a_zero, b_zero]
    · exact _root_.A354457.full_minima_equality n (by omega)

end A354457Endpoints
