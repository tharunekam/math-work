import ShellBounds
import SmoothPartCells

/-! Coprimality and totient for the squarefree large-prime modulus. -/

namespace A071324.PrimeShell

open Finset

def shellModulus (Y Z : ℕ) : ℕ := ∏ p ∈ primesBetween Y Z, p

theorem shellModulus_pos (Y Z : ℕ) : 0 < shellModulus Y Z :=
  prod_pos fun p hp => (mem_filter.mp hp).2.pos

theorem dvd_shellModulus {p Y Z : ℕ} (hp : p ∈ primesBetween Y Z) : p ∣ shellModulus Y Z :=
  dvd_prod_of_mem id hp

theorem valuationCellModulus_coprime_prime {Y S p : ℕ} (hp : p.Prime) (hYp : Y < p) :
    (valuationCellModulus Y S).Coprime p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hq
  have hqY := (mem_Ioc.mp hmem).2
  exact ((Nat.coprime_primes hprime hp).mpr (by omega)).pow_left _

theorem valuationCellModulus_coprime_shellModulus (Y S Z : ℕ) :
    (valuationCellModulus Y S).Coprime (shellModulus Y Z) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  exact valuationCellModulus_coprime_prime hprime (mem_Ioc.mp hmem).1

theorem valuationCellModulus_coprime_prime_mul_shellModulus {Y S Z p : ℕ} (hp : p.Prime)
    (hYp : Y < p) : (valuationCellModulus Y S).Coprime (p * shellModulus Y Z) := by
  exact Nat.coprime_mul_iff_right.mpr ⟨valuationCellModulus_coprime_prime hp hYp,
    valuationCellModulus_coprime_shellModulus Y S Z⟩

theorem shellZero_iff_coprime (Y Z n : ℕ) :
    shellZero Y Z n ↔ n.Coprime (shellModulus Y Z) := by
  unfold shellZero shellModulus
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    exact (((mem_filter.mp hp).2.coprime_iff_not_dvd).mpr (h p hp)).symm
  · intro h p hp
    exact ((mem_filter.mp hp).2.coprime_iff_not_dvd).mp (h p hp).symm

def fixedShell (Y Z p n : ℕ) : Prop :=
  p ∣ n ∧ ¬p^2 ∣ n ∧ ∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n

theorem fixedShell_mul_iff {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) (m : ℕ) :
    fixedShell Y Z p (p*m) ↔ (shellModulus Y Z).Coprime m := by
  have hpprime := (mem_filter.mp hp).2
  have hsqr : p^2 ∣ p*m ↔ p ∣ m := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_iff_left hpprime.pos
  constructor
  · rintro ⟨_, hsq, hother⟩
    apply Nat.Coprime.symm
    apply (shellZero_iff_coprime Y Z m).mp
    intro q hq hqm
    by_cases hqp : q = p
    · subst q
      exact hsq (hsqr.mpr hqm)
    · exact hother q hq hqp (dvd_mul_of_dvd_right hqm p)
  · intro h
    have hzero := (shellZero_iff_coprime Y Z m).mpr h.symm
    refine ⟨dvd_mul_right p m, fun hsq => hzero p hp (hsqr.mp hsq), ?_⟩
    intro q hq hqp hdiv
    have hprime := (mem_filter.mp hq).2
    have hnot : ¬q ∣ p := hprime.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes hprime hpprime).mpr hqp)
    exact (hprime.dvd_mul.mp hdiv).elim hnot (hzero q hq)

private theorem totient_prime_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hprimes (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hprimes q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hc, Nat.totient_prime hprime, ih hprimes]

theorem totient_shellModulus (Y Z : ℕ) :
    (shellModulus Y Z).totient = ∏ p ∈ primesBetween Y Z, (p-1) :=
  totient_prime_prod _ (fun _ hp => (mem_filter.mp hp).2)

theorem totient_shellModulus_div_eq_weight (Y Z : ℕ) :
    (((shellModulus Y Z).totient : ℕ) : ℝ) / (shellModulus Y Z : ℝ) = emptyShellWeight Y Z := by
  rw [totient_shellModulus]
  unfold shellModulus emptyShellWeight
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hprime := (mem_filter.mp hp).2
  rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
  have hr : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  field_simp

end A071324.PrimeShell
