import Mathlib

/-! Finite intervals of primes for the natural-density questions about the
alternating divisor sum. The upper endpoint is included. -/

namespace A071324.PrimeShell

open Finset

def primesBetween (U V : ℕ) : Finset ℕ :=
  (Ioc U V).filter Nat.Prime

noncomputable def reciprocalMass (U V : ℕ) : ℝ :=
  ∑ p ∈ primesBetween U V, (1 : ℝ) / p

theorem primesBetween_eq_sdiff (U V : ℕ) :
    primesBetween U V = (V + 1).primesBelow \ (U + 1).primesBelow := by
  ext p
  simp only [primesBetween, mem_filter, mem_Ioc, mem_sdiff, Nat.primesBelow, mem_range]
  constructor
  · rintro ⟨⟨hl, hr⟩, hp⟩
    exact ⟨⟨by omega, hp⟩, fun hn => by omega⟩
  · rintro ⟨⟨hr, hp⟩, hn⟩
    refine ⟨⟨?_, by omega⟩, hp⟩
    by_contra! h
    exact hn ⟨by omega, hp⟩

theorem exists_half_le_reciprocalMass (U : ℕ) :
    ∃ V : ℕ, (1 : ℝ) / 2 ≤ reciprocalMass U V := by
  refine ⟨4 ^ ((U + 1).primesBelow.card + 1), ?_⟩
  rw [reciprocalMass, primesBetween_eq_sdiff]
  exact one_half_le_sum_primes_ge_one_div (U + 1)

theorem reciprocalMass_eq_zero_of_le {U V : ℕ} (h : V ≤ U) :
    reciprocalMass U V = 0 := by
  have he : primesBetween U V = ∅ := by
    ext p
    simp only [primesBetween, mem_filter, mem_Ioc, notMem_empty, iff_false]
    omega
  simp [reciprocalMass, he]

theorem reciprocalMass_succ_le (U V : ℕ) :
    reciprocalMass U (V + 1) ≤ (1 : ℝ) / (V + 1 : ℕ) + reciprocalMass U V := by
  have hsub : primesBetween U (V + 1) ⊆ insert (V + 1) (primesBetween U V) := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hmem
    by_cases he : p = V + 1
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by omega⟩, hprime⟩))
  have hnot : V + 1 ∉ primesBetween U V := by
    simp [primesBetween]
  unfold reciprocalMass
  calc
    _ ≤ ∑ p ∈ insert (V + 1) (primesBetween U V), (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = _ := sum_insert hnot

theorem exists_reciprocalMass_cutoff (U : ℕ) (hU : 1 ≤ U) :
    ∃ V : ℕ, U < V ∧ (1 : ℝ) / 2 ≤ reciprocalMass U V ∧ reciprocalMass U V ≤ 1 := by
  classical
  let h := exists_half_le_reciprocalMass U
  let V := Nat.find h
  have hV : (1 : ℝ) / 2 ≤ reciprocalMass U V := Nat.find_spec h
  have hUV : U < V := by
    by_contra! hle
    rw [reciprocalMass_eq_zero_of_le hle] at hV
    norm_num at hV
  refine ⟨V, hUV, hV, ?_⟩
  have hlt : V - 1 < Nat.find h := by change V - 1 < V; omega
  have hprev : reciprocalMass U (V - 1) < (1 : ℝ) / 2 :=
    lt_of_not_ge (Nat.find_min h hlt)
  have hstep := reciprocalMass_succ_le U (V - 1)
  have heq : V - 1 + 1 = V := by omega
  rw [heq] at hstep
  have htwo : (2 : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast (show 2 ≤ V by omega)
  have hone : (1 : ℝ) / (V : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) htwo
  linarith

end A071324.PrimeShell
