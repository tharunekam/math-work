import TernarySupport

/-! A uniform lower bound at all positive integers, including the exceptional rows. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour

theorem mixed_count {n : ℕ} (hn : 0 < n) :
    mixed U (pairSums V shifts) n = Nat.log 4 n + 1 := by
  have hz : pairSumDirect U {0} := by
    intro a b c d _ hb _ hd he
    have h₁ : b=0 := hb
    have h₂ : d=0 := hd
    exact ⟨by omega, by omega⟩
  have hc := mixed_card_of_complements U V {0} shifts n cover direct hz direct_shifts
  unfold mixed
  rw [shift_count_for {0} shifts rfl rfl hn, zero_shift] at hc
  exact hc

/-- Uniqueness of the base-four splitting makes the overlap exactly the powers of four. -/
theorem intersection_eq_shifts : U ∩ pairSums V shifts = shifts := by
  have hv : 0 ∈ V := ⟨0,Thin.zero,rfl⟩
  ext n
  constructor
  · rintro ⟨hu, v, hV, e, ⟨k,hk⟩, he⟩
    change 4^k=e at hk
    subst e
    have eq := direct hu hv (power_thin k) hV (by omega : n+0=4^k+v)
    exact ⟨k,eq.1.symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨power_thin k,0,hv,4^k,⟨k,rfl⟩,Nat.zero_add _⟩

private theorem larger_power (i j : ℕ) (hle : i ≤ j) :
    Nat.log 4 (4^i+4^j) = j := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) hle
  have hpos : 0 < (4:ℕ)^j := pow_pos (by decide) _
  exact Nat.log_eq_of_pow_le_of_lt_pow (le_add_of_nonneg_left (Nat.zero_le _))
    (by rw [pow_succ]; omega)

/-- For a fixed sum of two powers of four, the larger summand is determined by the row. -/
theorem shifts_row_le_two (n : ℕ) : sumRep shifts n ≤ 2 := by
  classical
  let d := 4^(Nat.log 4 n)
  let possible : Finset (ℕ × ℕ) := {(d,n-d),(n-d,d)}
  have hcard : possible.card ≤ 2 := by
    exact Finset.card_le_two
  rw [sumRep_def]
  refine (Finset.card_le_card (t := possible) ?_).trans hcard
  rintro ⟨a,b⟩ hp
  obtain ⟨hs,⟨i,hi⟩,⟨j,hj⟩⟩ := Finset.mem_filter.mp hp
  have hs' : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hs
  change 4^i=a at hi
  change 4^j=b at hj
  subst a
  subst b
  rcases le_total i j with h | h
  · have hl : Nat.log 4 n = j := hs' ▸ larger_power i j h
    have hd : d = 4^j := by simp only [d,hl]
    have hsub : 4^i = n-4^j := by simp [← hs']
    have hp' : (4^i,4^j) = (n-d,d) := Prod.ext (hsub.trans (congrArg (fun t : ℕ => n-t) hd.symm)) hd.symm
    simp only [possible, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr hp'
  · have hs'' : 4^j+4^i=n := by omega
    have hl : Nat.log 4 n = i := hs'' ▸ larger_power j i h
    have hd : d = 4^i := by simp only [d,hl]
    have hsub : 4^j = n-4^i := by simp [← hs'']
    have hp' : (4^i,4^j) = (d,n-d) := Prod.ext hd.symm (hsub.trans (congrArg (fun t : ℕ => n-t) hd.symm))
    simp only [possible, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl hp'

/-- The same set satisfying the density-one exact formula has a global
logarithmic lower bound, with an absolute error of at most two from overlap. -/
theorem all_positive_lower (n : ℕ) (hn : 0 < n) : 2*Nat.log 4 n ≤ sumRep S n := by
  have h := twice_mixed_le_union_add_inter U (pairSums V shifts) n
  rw [mixed_count hn, intersection_eq_shifts] at h
  have hsmall := shifts_row_le_two n
  change 2 * Nat.log 4 n ≤ sumRep (U ∪ pairSums V shifts) n
  omega

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.intersection_eq_shifts
#print axioms Erdos66Certificates.BaseFour.shifts_row_le_two
#print axioms Erdos66Certificates.BaseFour.all_positive_lower
