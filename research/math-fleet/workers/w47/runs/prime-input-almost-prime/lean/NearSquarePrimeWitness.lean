import Mathlib

/-! A prime-gap bound on a single preceding square interval gives original prime
witnesses on both sides of every target in the next interval. -/

namespace A154258.NearSquarePrimeWitness

/-- Every half-open block of length `H` wholly inside the open square interval
contains a genuine prime. -/
def GapControl (m H : ℕ) : Prop := ∀ l : ℕ, (m - 1) ^ 2 < l → l + H ≤ m ^ 2 →
  ∃ p : ℕ, p.Prime ∧ l ≤ p ∧ p < l + H

private theorem fib_ratio (t : ℕ) : 3 * Nat.fib (t + 4) ≤ 5 * Nat.fib (t + 3) := by
  have e2 := Nat.fib_add_two (n := t)
  have e3 := Nat.fib_add_two (n := t + 1)
  have e4 := Nat.fib_add_two (n := t + 2)
  have h := Nat.fib_le_fib_succ (n := t)
  change Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) at e3
  change Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) at e4
  omega

private theorem choose_shift (m s A : ℕ) (hm : 96 ≤ m) (hs : s ≤ 2 * m) (hA : 16 * A ≤ m) :
    ∃ i : ℕ, 3 ≤ i ∧ m ≤ 8 * Nat.fib i ∧
      4 * (s + m / 4) ≤ 4 * (A + Nat.fib i) ∧ 4 * (A + Nat.fib i) ≤ 4 * s + 7 * m := by
  let t := s + m / 4 - A
  let k := Nat.greatestFib t
  have hsum : t + A = s + m / 4 := by dsimp [t]; omega
  have h3 : 3 ≤ k := Nat.le_greatestFib.mpr (show 2 ≤ t by omega)
  have hp : Nat.fib k ≤ t := Nat.fib_greatestFib_le t
  have hn : t < Nat.fib (k + 1) := Nat.lt_fib_greatestFib_add_one t
  obtain ⟨n, en⟩ : ∃ n : ℕ, k = n + 3 := ⟨k - 3, by omega⟩
  have hr : 3 * Nat.fib (k + 1) ≤ 5 * Nat.fib k := by rw [en]; exact fib_ratio n
  exact ⟨k + 1, by omega, by omega, by omega, by omega⟩

/-- The same two indices work on both sides. The ordinary Fibonacci summand is at
least `m / 8`. The squared index may be freely chosen subject to its parity and size. -/
theorem bracket_all_targets (m H : ℕ) (hm : 96 ≤ m) (hH : 32 * H ≤ m) (ctl : GapControl m H)
    (j : ℕ) (hj : 1 < j) (hodd : Odd (Nat.fib j)) (hsize : 16 * Nat.fib j ^ 2 ≤ m)
    (s : ℕ) (hs : s ≤ 2 * m) :
    ∃ i p q : ℕ, 1 < i ∧ 1 < j ∧ Odd (Nat.fib j) ∧ m ≤ 8 * Nat.fib i ∧
      p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ (m - 1) ^ 2 < p ∧ q < m ^ 2 ∧
      (let a := Nat.fib i + Nat.fib j ^ 2
       p + a < m ^ 2 + s ∧ m ^ 2 + s ≤ p + a + H ∧
       m ^ 2 + s < q + a ∧ q + a ≤ m ^ 2 + s + H) := by
  let A := Nat.fib j ^ 2
  obtain ⟨i, hi, fi, hlow, hhigh⟩ := choose_shift m s A hm hs hsize
  let x := m ^ 2 + s - (A + Nat.fib i)
  have he : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
    cases m with
    | zero => omega
    | succ b => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  have prev : 3 ≤ (m - 1) ^ 2 := by
    have hb : 2 ≤ m - 1 := by omega
    have := Nat.pow_le_pow_left hb 2
    omega
  have hx : x + (A + Nat.fib i) = m ^ 2 + s := by dsimp [x]; omega
  obtain ⟨p, hp, pl, pu⟩ := ctl (x - H) (by omega) (by omega)
  obtain ⟨q, hq, ql, qu⟩ := ctl (x + 1) (by omega) (by omega)
  refine ⟨i, p, q, by omega, hj, hodd, fi, hp, hp.odd_of_ne_two (by omega),
    hq, hq.odd_of_ne_two (by omega), by omega, by omega, ?_⟩
  change p + (Nat.fib i + A) < m ^ 2 + s ∧ m ^ 2 + s ≤ p + (Nat.fib i + A) + H ∧
    m ^ 2 + s < q + (Nat.fib i + A) ∧ q + (Nat.fib i + A) ≤ m ^ 2 + s + H
  omega

/-- For disjoint bad blocks routed to consecutive prime gaps, each fiber consumes
`H` positions per block. Squaring the gap capacity controls all exceptional blocks. -/
theorem charge_bad_blocks {α β : Type*} [DecidableEq β] (bad : Finset α) (gaps : Finset β)
    (owner : α → β) (length : β → ℕ) (H : ℕ) (routes : ∀ a ∈ bad, owner a ∈ gaps)
    (packed : ∀ g ∈ gaps, (bad.filter (fun a => owner a = g)).card * H ≤ length g) :
    bad.card * H ^ 2 ≤ ∑ g ∈ gaps, (length g) ^ 2 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise routes, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g hg
  let c := (bad.filter (fun a => owner a = g)).card
  have hc : c * H ≤ length g := packed g hg
  change c * H ^ 2 ≤ length g ^ 2
  by_cases h : c = 0
  · simp [h]
  · have h1 : 1 ≤ c := Nat.pos_of_ne_zero h
    have hl : H ≤ length g := (show H ≤ c * H by simpa using Nat.mul_le_mul_right H h1).trans hc
    calc
      c * H ^ 2 = (c * H) * H := by ring
      _ ≤ length g * length g := Nat.mul_le_mul hc hl
      _ = length g ^ 2 := by ring

end A154258.NearSquarePrimeWitness

#print axioms A154258.NearSquarePrimeWitness.bracket_all_targets
#print axioms A154258.NearSquarePrimeWitness.charge_bad_blocks
