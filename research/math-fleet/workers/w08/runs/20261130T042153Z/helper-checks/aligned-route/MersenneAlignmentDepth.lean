import Mathlib

/-!
Exact deep R4 alignment supplies prime-power depth for every prime p ≤ L.

The three private factorial helpers below are adapted from the existing
same-repository reduction
reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean,
Git blob dc5d6dd8b3463f8d5600dea352d6ee35bd440c63 at snapshot
3b6b263ff8e2e361638a5e5ba920cb7989d174dc.
They retain the existing R4 proof; its odd-prime alignment follows R2 and
@futurum-dev's checked small-prime argument.
This file packages the depth interface; it is not a new catalog solution.
-/

open Finset
open scoped BigOperators

namespace Research.Erdos396.MersenneAlignmentDepth

private lemma two_rows_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L)
    (hy : 1 ≤ y) (hyL : y ≤ L) (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [prod_pair (by omega)]
    congr 1 <;> omega
  rw [← prod_range_add_one_eq_factorial, hprod]
  apply prod_dvd_prod_of_subset
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  exact mem_range.mpr (by omega)

private theorem factorial_split {L s : ℕ}
    (hv : s - 1 ≤ L.factorial.factorization 2) :
    2 ^ (s - 1) * (L.factorial / 2 ^ (s - 1)) = L.factorial :=
  Nat.mul_div_cancel'
    ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr hv)

private lemma small_pow_odd {p L s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hv : s - 1 ≤ L.factorial.factorization 2) (hpL : p ≤ L) :
    p ^ (max (L.factorial.factorization p) (Nat.log p L + 1)) ∣
      (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
  let m := Nat.log p L
  let P := ∏ q ∈ (Ioc (L / 2) L).filter Nat.Prime, q
  have hf := factorial_split hv
  have hLn : L ≠ 0 := (hp.pos.trans_le hpL).ne'
  have hm : 1 ≤ m :=
    (Nat.le_log_iff_pow_le hp.one_lt hLn).mpr (by simpa using hpL)
  have hpm := Nat.pow_log_le_self p hLn
  have hF : p ^ L.factorial.factorization p ∣ L.factorial * P :=
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr le_rfl).mul_right P
  have hF' : p ^ (m + 1) ∣ L.factorial * P := by
    by_cases htwo : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hme : m = 1
      · have hprod := two_rows_dvd_factorial (x := p) (y := 2 * p) hp.pos hpL
          (by have := hp.pos; omega) htwo (by have := hp.pos; omega)
        have haux : p ^ 2 ∣ p * (2 * p) := ⟨2, by ring⟩
        rw [hme]
        exact haux.trans hprod
      · have hne : p ^ m ≠ p := by
          have hpp : p < p ^ 2 := by nlinarith [hp.two_le]
          exact ne_of_gt (hpp.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
        rw [pow_succ]
        exact two_rows_dvd_factorial (pow_pos hp.pos _) hpm hp.pos hpL hne
    · have hlt : L < p ^ 2 := by nlinarith [hp.two_le]
      have he : m = 1 := by
        have ht := Nat.log_lt_of_lt_pow (by omega : L ≠ 0) hlt
        change m < 2 at ht
        omega
      have hprod : p ∣ P := dvd_prod_of_mem _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hp⟩)
      simpa [he, pow_two] using mul_dvd_mul (Nat.dvd_factorial hp.pos hpL) hprod
  have hfull : p ^ max (L.factorial.factorization p) (m + 1) ∣
      2 ^ (s - 1) * (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
    rw [← mul_assoc, hf]
    rcases max_choice (L.factorial.factorization p) (m + 1) with e | e
    · simpa only [e] using hF
    · simpa only [e] using hF'
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp₂
    (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  exact ((hcp.pow_right _).pow_left _).dvd_of_dvd_mul_left hfull

/-- The reduced factorial alignment gives a power exceeding L at every small prime.
The additional Mersenne-divisor hypothesis used for full R4 payment is not needed
for this depth consequence. -/
theorem prime_power_depth (N L s : ℕ)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1) :
    ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a := by
  intro p hp hpL
  by_cases hp₂ : p = 2
  · subst p
    have hf := factorial_split hbudget
    have hquot : L.factorial / 2 ^ (s - 1) ≠ 0 := by
      intro hz
      exact Nat.factorial_ne_zero L (by simpa [hz] using hf.symm)
    have hval : s - 1 + (L.factorial / 2 ^ (s - 1)).factorization 2 =
        L.factorial.factorization 2 := by
      have h := congrArg (fun x : ℕ => x.factorization 2) hf
      rwa [Nat.factorization_mul (pow_ne_zero _ (by decide)) hquot,
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two] at h
    have hpow : 2 ^ (L.factorial.factorization 2 - (s - 1)) ∣
        L.factorial / 2 ^ (s - 1) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hquot).mpr (by omega)
    exact ⟨_, (hpow.mul_right _).trans halign, hbinary⟩
  · let a := max (L.factorial.factorization p) (Nat.log p L + 1)
    have hpow : p ^ a ∣ (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) :=
      small_pow_odd hp hp₂ hbudget hpL
    have hlarge : L < p ^ a :=
      (Nat.lt_pow_succ_log_self hp.one_lt L).trans_le
        (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
    exact ⟨a, hpow.trans halign, hlarge⟩

end Research.Erdos396.MersenneAlignmentDepth

