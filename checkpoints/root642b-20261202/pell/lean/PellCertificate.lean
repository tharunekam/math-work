module

public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-
Certificate interface for the positive-index assertion in Zhi-Wei Sun,
"Mixed sums of primes and other terms", Conjecture 1.7, arXiv:0901.3075.
This file proves a general verifier implication. It supplies no counterexample
to the multiplier-two conjecture and makes no novelty or prize claim.
-/

namespace SunPellCertificate

def pellPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 => let v := pellPair k; (v.2, 2 * v.2 + v.1)

def pell (k : Nat) : Nat := (pellPair k).1

theorem pell_zero : pell 0 = 0 := rfl
theorem pell_one : pell 1 = 1 := rfl
theorem pell_step (k : Nat) : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl

theorem pell_increases (k : Nat) : pell k < pell (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by omega, pell_step]
    omega

theorem pell_monotone {a b : Nat} (h : a ≤ b) : pell a ≤ pell b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (pell_increases (a + k)))

def Represents (multiplier n : Nat) : Prop :=
  ∃ p s t : Nat, p.Prime ∧ p % 2 = 1 ∧ 0 < s ∧ 0 < t ∧
    n = p + pell s + multiplier * pell t

def Conjecture : Prop := ∀ n : Nat, 5 < n → Represents 2 n

def pairBad (multiplier n s t divisor : Nat) : Bool :=
  let shift := pell s + multiplier * pell t
  decide (n < shift + 3) || decide ((n - shift) % 2 = 0) ||
    (decide (1 < divisor) && decide (divisor < n - shift) &&
      decide ((n - shift) % divisor = 0))

theorem pairBad_sound {c n s t d p : Nat}
    (bad : pairBad c n s t d = true) (hp : p.Prime) (odd : p % 2 = 1)
    (eqn : n = p + pell s + c * pell t) : False := by
  have htwo := hp.two_le
  have hthree : 3 ≤ p := by omega
  have hsub : n - (pell s + c * pell t) = p := by omega
  simp only [pairBad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at bad
  rcases bad with (small | even) | ⟨⟨lo, hi⟩, dv⟩
  · omega
  · rw [hsub] at even
    omega
  · rw [hsub] at hi dv
    have dvd : d ∣ p := Nat.dvd_of_mod_eq_zero dv
    rcases hp.eq_one_or_self_of_dvd d dvd with h | h <;> omega

def check (multiplier n cutoff : Nat) (divisor : Nat → Nat → Nat) : Bool :=
  decide (5 < n) && decide (n < pell cutoff) &&
    (List.range cutoff).all (fun s =>
      (List.range cutoff).all (fun t =>
        decide (s = 0 ∨ t = 0) || pairBad multiplier n s t (divisor s t)))

theorem check_sound {c n cutoff : Nat} {divisor : Nat → Nat → Nat}
    (positive : 1 ≤ c) (checked : check c n cutoff divisor = true) :
    ¬ Represents c n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨_, bound⟩, allPairs⟩
  rintro ⟨p, s, t, hp, odd, hs, ht, eqn⟩
  have hsbound : pell s ≤ n := by omega
  have htbound : pell t ≤ n := by
    have hm := Nat.mul_le_mul_right (pell t) positive
    simp only [Nat.one_mul] at hm
    omega
  have si : s < cutoff := by
    by_contra h
    have hmono := pell_monotone (Nat.le_of_not_gt h)
    omega
  have ti : t < cutoff := by
    by_contra h
    have hmono := pell_monotone (Nat.le_of_not_gt h)
    omega
  have row := List.all_eq_true.mp allPairs s (List.mem_range.mpr si)
  have cell := List.all_eq_true.mp row t (List.mem_range.mpr ti)
  have nonzero : ¬ (s = 0 ∨ t = 0) := by omega
  have bad : pairBad c n s t (divisor s t) = true := by
    simpa only [nonzero, decide_false, Bool.false_or] using cell
  exact pairBad_sound bad hp odd eqn

theorem refutes_conjecture {n cutoff : Nat} {divisor : Nat → Nat → Nat}
    (checked : check 2 n cutoff divisor = true) : ¬ Conjecture := by
  have hn : 5 < n := by
    have components := checked
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at components
    exact components.1.1
  intro conjecture
  exact check_sound (by decide) checked (conjecture n hn)

#print axioms check_sound
#print axioms refutes_conjecture

end SunPellCertificate
