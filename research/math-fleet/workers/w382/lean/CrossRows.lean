import Parity
import CatalogueCNF

namespace Erdos142Interval90.CrossRows

open CatalogueCNF

/-- The original progression starts at 2i or 2i+1 and has difference 2r+1. -/
inductive Step where
  | even (i r : Nat)
  | odd (i r : Nat)

def blocked (fixed : Nat) (col : Nat → Nat) : Step → Nat
  | .even i r =>
    if i+3*r+1 < 45 ∧ fixed.testBit i = true ∧ fixed.testBit (i+2*r+1) = true
    then col (i+r) &&& col (i+3*r+1) else 0
  | .odd i r =>
    if i+3*r+2 < 45 ∧ fixed.testBit (i+r+1) = true ∧ fixed.testBit (i+3*r+2) = true
    then col i &&& col (i+2*r+1) else 0

def unionRows (fixed : Nat) (col : Nat → Nat) : List Step → Nat
  | [] => 0
  | s :: ss => blocked fixed col s ||| unionRows fixed col ss

theorem clear_step {e o : Nat → Bool} (mix : Mixed e o 45) {fixed : Nat}
    (selected : Contains e 45 fixed) {col : Nat → Nat} {t : Nat}
    (valid : ∀ j < 45, (col j).testBit t = true → o j = true) (z : Step) :
    (blocked fixed col z).testBit t = false := by
  cases z with
  | even i r =>
    by_cases h : i+3*r+1 < 45 ∧ fixed.testBit i = true ∧ fixed.testBit (i+2*r+1) = true
    · rw [blocked, if_pos h]
      apply Bool.eq_false_iff.mpr
      intro live
      simp only [Nat.testBit_and, Bool.and_eq_true] at live
      exact mix.1 i r h.1 (selected i (by omega) h.2.1) (valid _ (by omega) live.1)
        (selected _ (by omega) h.2.2) (valid _ h.1 live.2)
    · simp [blocked,h]
  | odd i r =>
    by_cases h : i+3*r+2 < 45 ∧ fixed.testBit (i+r+1) = true ∧ fixed.testBit (i+3*r+2) = true
    · rw [blocked, if_pos h]
      apply Bool.eq_false_iff.mpr
      intro live
      simp only [Nat.testBit_and, Bool.and_eq_true] at live
      exact mix.2 i r h.1 (valid _ (by omega) live.1) (selected _ (by omega) h.2.1)
        (valid _ (by omega) live.2) (selected _ h.1 h.2.2)
    · simp [blocked,h]

theorem clear_union {e o : Nat → Bool} (mix : Mixed e o 45) {fixed : Nat}
    (selected : Contains e 45 fixed) {col : Nat → Nat} {t : Nat}
    (valid : ∀ j < 45, (col j).testBit t = true → o j = true) (rows : List Step) :
    (unionRows fixed col rows).testBit t = false := by
  induction rows with
  | nil => simp [unionRows]
  | cons row tail ih => simp [unionRows, Nat.testBit_or, clear_step mix selected valid row, ih]

theorem no_pair {e o : Nat → Bool} (mix : Mixed e o 45) {fixed : Nat}
    (selected : Contains e 45 fixed) {col : Nat → Nat} {t number : Nat} (inside : t < number)
    (valid : ∀ j < 45, (col j).testBit t = true → o j = true) (rows : List Step)
    (covers : unionRows fixed col rows = 2^number-1) : False := by
  have clear := clear_union mix selected valid rows
  rw [covers, Nat.testBit_two_pow_sub_one] at clear
  simp [inside] at clear

#print axioms clear_step
#print axioms no_pair
end Erdos142Interval90.CrossRows
