import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import ResidualDyadicSearch6070

/-! Complete finite-set enumeration for the bounded-support stripped Euler equation. -/

namespace ResidualEffectiveBound

private theorem products_toFinset (ps : List ℕ) (distinct : ps.Nodup) :
    numerator ps = ∏ p ∈ ps.toFinset, (1 + p) ∧ denominator ps = ∏ p ∈ ps.toFinset, p := by
  induction ps with
  | nil => simp [numerator, denominator]
  | cons p ps ih =>
    obtain ⟨outside, distinct⟩ := List.nodup_cons.mp distinct
    have fresh : p ∉ ps.toFinset := by simpa using outside
    obtain ⟨hn, hd⟩ := ih distinct
    simp [numerator, denominator, fresh, hn, hd, Nat.add_comm]

/-- The canonical increasing list of a finite set occurs in the dyadic search
exactly when the set satisfies the registered product equation and support restrictions. -/
theorem sort_mem_dyadicFactorSearch_iff (accept : ℕ → Bool) (slots N k₀ lower a : ℕ)
    (S : Finset ℕ) (hk : 1 ≤ k₀) :
    (a, S.sort) ∈ dyadicFactorSearch accept 1 slots N k₀ lower ↔
      k₀ ≤ a + 1 ∧ S.card ≤ slots ∧ (∀ p ∈ S, lower ≤ p ∧ accept p = true) ∧
      (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k₀) * N * ∏ p ∈ S, p := by
  have ordered : S.sort.Pairwise (fun p q => p + 1 ≤ q) := S.sortedLT_sort.pairwise
  obtain ⟨hn, hd⟩ := products_toFinset S.sort (S.sort_nodup (· ≤ ·))
  rw [Finset.sort_toFinset] at hn hd
  rw [mem_dyadicFactorSearch_iff _ _ _ _ _ _ _ _ hk]
  simp only [Finset.length_sort, Finset.mem_sort, ordered, true_and, hn, hd]

/-- Enumerate exponent and finite-set pairs with the given factor filter and support cap. -/
def dyadicFinsetSearch (accept : ℕ → Bool) (slots N k₀ lower : ℕ) : List (ℕ × Finset ℕ) :=
  (dyadicFactorSearch accept 1 slots N k₀ lower).map fun (a, ps) => (a, ps.toFinset)

/-- Soundness and completeness directly for finite sets in the original Euler balance. -/
theorem mem_dyadicFinsetSearch_iff (accept : ℕ → Bool) (slots N k₀ lower a : ℕ)
    (S : Finset ℕ) (hk : 1 ≤ k₀) :
    (a, S) ∈ dyadicFinsetSearch accept slots N k₀ lower ↔
      k₀ ≤ a + 1 ∧ S.card ≤ slots ∧ (∀ p ∈ S, lower ≤ p ∧ accept p = true) ∧
      (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k₀) * N * ∏ p ∈ S, p := by
  rw [← sort_mem_dyadicFactorSearch_iff _ _ _ _ _ _ _ hk]
  constructor
  · intro hm
    obtain ⟨⟨b, ps⟩, inSearch, eqn⟩ := List.mem_map.mp hm
    change (b, ps.toFinset) = (a, S) at eqn
    cases eqn
    obtain ⟨_, _, _, increasing, _⟩ :=
      (mem_dyadicFactorSearch_iff _ _ _ _ _ _ _ _ hk).mp inSearch
    have strictly : ps.Pairwise (· < ·) := increasing
    have distinct : ps.Nodup := strictly.imp Nat.ne_of_lt
    have sorted : ps.toFinset.sort = ps :=
      (List.toFinset_sort (· ≤ ·) distinct).mpr (strictly.imp Nat.le_of_lt)
    simpa only [sorted] using inSearch
  · intro hm
    apply List.mem_map.mpr
    exact ⟨(a, S.sort), hm, by simp⟩

end ResidualEffectiveBound
