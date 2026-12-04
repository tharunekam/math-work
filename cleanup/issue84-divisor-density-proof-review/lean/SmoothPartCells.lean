import PrimeLogBound

/-! Small-prime valuation cells and agreement of divisor tests at a cutoff. -/

namespace A071324.PrimeShell

open Finset

theorem smoothPart_pos (Y n : ℕ) : 0 < smoothPart Y n :=
  prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _

theorem factorization_smoothPart (Y n q : ℕ) :
    (smoothPart Y n).factorization q =
      if q ∈ primesBetween 0 Y then n.factorization q else 0 := by
  classical
  unfold smoothPart
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)]
  calc
    _ = ∑ p ∈ primesBetween 0 Y, if p = q then n.factorization q else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2.factorization_pow]
      by_cases he : p = q
      · subst p
        simp
      · simp [he, Ne.symm he]
    _ = _ := by simp

theorem smoothPart_eq_iff_on_primes {Y n S : ℕ} (hS : smoothPart Y S = S) :
    smoothPart Y n = S ↔ ∀ p ∈ primesBetween 0 Y, n.factorization p = S.factorization p := by
  constructor
  · intro he p hp
    have h := congrArg (fun k : ℕ => k.factorization p) he
    simpa [factorization_smoothPart, hp] using h
  · intro hs
    calc
      smoothPart Y n = smoothPart Y S := by
        unfold smoothPart
        apply prod_congr rfl
        intro p hp
        rw [hs p hp]
      _ = S := hS

theorem smoothPart_idem (Y n : ℕ) : smoothPart Y (smoothPart Y n) = smoothPart Y n := by
  unfold smoothPart at 1
  change (∏ p ∈ primesBetween 0 Y, p ^ (smoothPart Y n).factorization p) =
    ∏ p ∈ primesBetween 0 Y, p ^ n.factorization p
  apply prod_congr rfl
  intro p hp
  rw [factorization_smoothPart, if_pos hp]

/-- A congruence description valid for arbitrary natural inputs, including zero. -/
def inValuationCell (Y S n : ℕ) : Prop :=
  ∀ p ∈ primesBetween 0 Y, p ^ S.factorization p ∣ n ∧ ¬p ^ (S.factorization p+1) ∣ n

def valuationCellModulus (Y S : ℕ) : ℕ :=
  ∏ p ∈ primesBetween 0 Y, p ^ (S.factorization p + 1)

theorem smoothPart_eq_iff_cell {Y S n : ℕ} (hn : 0 < n) (hS : smoothPart Y S = S) :
    smoothPart Y n = S ↔ inValuationCell Y S n := by
  rw [smoothPart_eq_iff_on_primes hS]
  constructor
  · intro h p hp
    have hprime := (mem_filter.mp hp).2
    rw [hprime.pow_dvd_iff_le_factorization hn.ne', hprime.pow_dvd_iff_le_factorization hn.ne']
    have he := h p hp
    omega
  · intro h p hp
    have hprime := (mem_filter.mp hp).2
    have he := h p hp
    rw [hprime.pow_dvd_iff_le_factorization hn.ne', hprime.pow_dvd_iff_le_factorization hn.ne'] at he
    omega

theorem inValuationCell_periodic (Y S : ℕ) :
    Function.Periodic (inValuationCell Y S) (valuationCellModulus Y S) := by
  intro n
  apply propext
  have hd {d : ℕ} (h : d ∣ valuationCellModulus Y S) :
      (d ∣ n + valuationCellModulus Y S) ↔ d ∣ n := by
    exact dvd_add_left h
  have powers (p : ℕ) (hp : p ∈ primesBetween 0 Y) :
      p ^ (S.factorization p + 1) ∣ valuationCellModulus Y S :=
    dvd_prod_of_mem _ hp
  constructor
  · intro h p hp
    have h1 := powers p hp
    have h0 := (pow_dvd_pow p (Nat.le_succ _)).trans h1
    exact ⟨(hd h0).mp (h p hp).1, fun hx => (h p hp).2 ((hd h1).mpr hx)⟩
  · intro h p hp
    have h1 := powers p hp
    have h0 := (pow_dvd_pow p (Nat.le_succ _)).trans h1
    exact ⟨(hd h0).mpr (h p hp).1, fun hx => (h p hp).2 ((hd h1).mp hx)⟩

theorem dvd_iff_of_small_factorization {Z d a b : ℕ} (hd : 0 < d) (hZ : d ≤ Z)
    (ha : 0 < a) (hb : 0 < b)
    (he : ∀ p ∈ primesBetween 0 Z, a.factorization p = b.factorization p) :
    d ∣ a ↔ d ∣ b := by
  rw [← Nat.factorization_prime_le_iff_dvd hd.ne' ha.ne',
    ← Nat.factorization_prime_le_iff_dvd hd.ne' hb.ne']
  have hi (p : ℕ) (hp : Nat.Prime p) :
      (d.factorization p ≤ a.factorization p) ↔ (d.factorization p ≤ b.factorization p) := by
    by_cases h : p ≤ Z
    · rw [he p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, h⟩, hp⟩)]
    · rw [Nat.factorization_eq_zero_of_lt (by omega : d < p)]
      simp
  exact ⟨fun h p hp => (hi p hp).mp (h p hp), fun h p hp => (hi p hp).mpr (h p hp)⟩

theorem dvd_smoothPart_iff {Y d n : ℕ} (hd : 0 < d) (hy : d ≤ Y) (hn : 0 < n) :
    d ∣ n ↔ d ∣ smoothPart Y n := by
  apply dvd_iff_of_small_factorization hd hy hn (smoothPart_pos Y n)
  intro p hp
  rw [factorization_smoothPart, if_pos hp]

theorem dvd_iff_empty_shell {Y Z d n : ℕ} (hd : 0 < d) (hz : d ≤ Z) (hn : 0 < n)
    (h0 : ∀ p ∈ primesBetween Y Z, ¬p ∣ n) :
    d ∣ n ↔ d ∣ smoothPart Y n := by
  apply dvd_iff_of_small_factorization hd hz hn (smoothPart_pos Y n)
  intro p hp
  rw [factorization_smoothPart]
  split_ifs with hsmall
  · rfl
  · obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    have hY : Y < p := by
      by_contra! h
      exact hsmall (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, h⟩, hprime⟩)
    exact Nat.factorization_eq_zero_of_not_dvd
      (h0 p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hY, (mem_Ioc.mp hmem).2⟩, hprime⟩))

theorem dvd_iff_single_shell {Y Z d n q : ℕ} (hd : 0 < d) (hz : d ≤ Z) (hn : 0 < n)
    (hq : Nat.Prime q) (hYq : Y < q)
    (h1 : ∀ p ∈ primesBetween Y Z, n.factorization p = if p = q then 1 else 0) :
    d ∣ n ↔ d ∣ smoothPart Y n * q := by
  apply dvd_iff_of_small_factorization hd hz hn (Nat.mul_pos (smoothPart_pos Y n) hq.pos)
  intro p hp
  rw [Nat.factorization_mul (smoothPart_pos Y n).ne' hq.ne_zero, Finsupp.add_apply,
    factorization_smoothPart, hq.factorization]
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  by_cases hsmall : p ≤ Y
  · have hgood : p ∈ primesBetween 0 Y := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hsmall⟩, hprime⟩
    have hne : p ≠ q := by omega
    simp [hgood, hne, Ne.symm hne]
  · have hno : p ∉ primesBetween 0 Y := by
      intro h
      exact hsmall (mem_Ioc.mp (mem_filter.mp h).1).2
    have hshell : p ∈ primesBetween Y Z :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (mem_Ioc.mp hmem).2⟩, hprime⟩
    rw [h1 p hshell]
    by_cases he : p = q
    · subst p
      simp [hno]
    · simp [hno, he, Ne.symm he]

/-- The larger-prime factors are unrestricted in both shell predicates. -/
def shellZero (Y Z n : ℕ) : Prop :=
  ∀ p ∈ primesBetween Y Z, ¬p ∣ n

def shellOne (Y U V Z n : ℕ) : Prop :=
  ∃ p ∈ primesBetween U V, p ∣ n ∧ ¬p^2 ∣ n ∧
    ∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n

theorem singletonShell_dvd_witness {Y U V Z n : ℕ} (hn : 0 < n) (hYU : Y ≤ U)
    (hc : shellOne Y U V Z n) :
    ∃ p ∈ primesBetween U V, ∀ d : ℕ, 0 < d → d ≤ Z →
      (d ∣ n ↔ d ∣ smoothPart Y n * p) := by
  obtain ⟨p, hp, hpn, hsquare, hother⟩ := hc
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  have hYp : Y < p := lt_of_le_of_lt hYU (mem_Ioc.mp hmem).1
  have hone : n.factorization p = 1 := by
    have hlo := (hprime.dvd_iff_one_le_factorization hn.ne').mp hpn
    rw [hprime.pow_dvd_iff_le_factorization hn.ne'] at hsquare
    omega
  refine ⟨p, hp, ?_⟩
  intro d hd hz
  apply dvd_iff_single_shell hd hz hn hprime hYp
  intro q hq
  by_cases he : q = p
  · subst q
    simp [hone]
  · simpa only [if_neg he] using Nat.factorization_eq_zero_of_not_dvd (hother q hq he)

end A071324.PrimeShell
