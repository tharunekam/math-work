import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace SunMultiplicity

def ordinaryIndex (k i : ℕ) := 30*k + 3*i + 2
def squaredIndex (k j e : ℕ) := 3*k + 3*j + e
def gridShift (k e i j : ℕ) :=
  Nat.fib (ordinaryIndex k i) + Nat.fib (squaredIndex k j e) ^ 2

theorem triple_parity (a : ℕ) :
    Nat.fib (3*a) % 2 = 0 ∧ Nat.fib (3*a+1) % 2 = 1 ∧ Nat.fib (3*a+2) % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rcases ih with ⟨_, h₁, h₂⟩
    have third : Nat.fib (3*a+3) % 2 = 0 := by
      change Nat.fib ((3*a+1)+2) % 2 = 0
      rw [Nat.fib_add_two, Nat.add_mod, h₁, h₂]
    have fourth : Nat.fib (3*a+4) % 2 = 1 := by
      change Nat.fib ((3*a+2)+2) % 2 = 1
      rw [Nat.fib_add_two, Nat.add_mod, h₂, third]
    have fifth : Nat.fib (3*a+5) % 2 = 1 := by
      change Nat.fib ((3*a+3)+2) % 2 = 1
      rw [Nat.fib_add_two, Nat.add_mod, third, fourth]
    rw [show 3*(a+1) = 3*a+3 by omega]
    exact ⟨third, fourth, fifth⟩

theorem ordinary_odd (k i : ℕ) : Odd (Nat.fib (ordinaryIndex k i)) := by
  have h := (triple_parity (10*k+i)).2.2
  have eq : ordinaryIndex k i = 3*(10*k+i)+2 := by unfold ordinaryIndex; omega
  rw [eq]
  exact Nat.odd_iff.mpr h

theorem squared_parity (k j e : ℕ) (he : e ≤ 1) :
    Nat.fib (squaredIndex k j e) % 2 = e := by
  have h := triple_parity (k+j)
  have eq : 3*k + 3*j = 3*(k+j) := by omega
  unfold squaredIndex
  rw [eq]
  interval_cases e <;> simp_all

private theorem fib_upper (n : ℕ) : Nat.fib n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      rw [Nat.fib_add_two, pow_succ]
      have h := Nat.fib_le_fib_succ (n := m)
      omega

theorem grid_upper {k i j e : ℕ} (hi : i < k) (hj : j < k) (he : e ≤ 1) :
    gridShift k e i j ≤ 2^(40*k) := by
  let d := 40*k-1
  have hs : ordinaryIndex k i ≤ d := by dsimp [ordinaryIndex,d]; omega
  have ht : squaredIndex k j e * 2 ≤ d := by dsimp [squaredIndex,d]; omega
  have f := (fib_upper _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  have sq : Nat.fib (squaredIndex k j e) ^ 2 ≤ 2^d := by
    calc
      _ ≤ (2 ^ squaredIndex k j e) ^ 2 := Nat.pow_le_pow_left (fib_upper _) _
      _ = 2 ^ (squaredIndex k j e * 2) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have h : d+1=40*k := by dsimp [d]; omega
  unfold gridShift
  calc
    _ ≤ 2^d + 2^d := Nat.add_le_add f sq
    _ = 2^(40*k) := by rw [← h, pow_succ]; omega

private theorem row_order {k e i i' j j' : ℕ} (hi : i < i') (hj : j < k) (he : e ≤ 1) :
    gridShift k e i j < gridShift k e i' j' := by
  let t := squaredIndex k j e
  let s := ordinaryIndex k i
  have positive : 0 < Nat.fib (t+1) := Nat.fib_pos.mpr (by omega)
  have small : Nat.fib t ^ 2 < Nat.fib (2*t+1) := by
    rw [Nat.fib_two_mul_add_one]
    have square_pos : 0 < Nat.fib (t+1)^2 := pow_pos positive 2
    omega
  have idx : 2*t+1 ≤ s+1 := by dsimp [t,s,squaredIndex,ordinaryIndex]; omega
  have next : s+2 ≤ ordinaryIndex k i' := by dsimp [s,ordinaryIndex]; omega
  calc
    gridShift k e i j < Nat.fib s + Nat.fib (s+1) :=
      Nat.add_lt_add_left (small.trans_le (Nat.fib_mono idx)) _
    _ = Nat.fib (s+2) := Nat.fib_add_two.symm
    _ ≤ Nat.fib (ordinaryIndex k i') := Nat.fib_mono next
    _ ≤ gridShift k e i' j' := Nat.le_add_right _ _

theorem grid_injective {k e i i' j j' : ℕ} (hj : j < k) (hj' : j' < k) (he : e ≤ 1)
    (eq : gridShift k e i j = gridShift k e i' j') : i = i' ∧ j = j' := by
  have ei : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact False.elim ((row_order h hj he).ne eq)
    · exact h
    · exact False.elim ((row_order h hj' he).ne eq.symm)
  subst i'
  refine ⟨rfl, ?_⟩
  have strict {a b : ℕ} (hab : a < b) : gridShift k e i a < gridShift k e i b := by
    have lo : 2 ≤ squaredIndex k a e := by unfold squaredIndex; omega
    have lt : squaredIndex k a e < squaredIndex k b e := by unfold squaredIndex; omega
    have fib := (Nat.fib_lt_fib lo).mpr lt
    unfold gridShift
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_left fib (by decide : 2 ≠ 0)) _
  rcases lt_trichotomy j j' with h | h | h
  · exact False.elim ((strict h).ne eq)
  · exact h
  · exact False.elim ((strict h).ne eq.symm)

#print axioms grid_upper
#print axioms grid_injective
#print axioms ordinary_odd
#print axioms squared_parity
end SunMultiplicity
