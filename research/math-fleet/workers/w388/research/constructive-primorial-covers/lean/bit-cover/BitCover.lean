prelude
import Init.Data.Nat.Bitwise.Lemmas
import CoverBlock

namespace W388BitCover
open W388CoverCertificate

/-- The set bits are offsets obtained by adding multiples of the row period. -/
def lattice (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let previous := lattice p k
    previous ||| (previous <<< (p * 2 ^ k))

theorem lattice_sound {p k n : Nat} (h : (lattice p k).testBit n = true) : p ∣ n := by
  induction k generalizing n with
  | zero =>
    have he : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    subst n
    exact Nat.dvd_zero p
  | succ k ih =>
    simp only [lattice, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with same | ⟨bound, later⟩
    · exact ih same
    · have lifted := Nat.dvd_add (show p ∣ p * 2 ^ k from ⟨2 ^ k, rfl⟩) (ih later)
      have eq : p * 2 ^ k + (n - p * 2 ^ k) = n := by omega
      rwa [eq] at lifted

inductive Rows where
  | one (divisor residue depth : Nat)
  | merge (left right : Rows)

def Rows.mask : Rows → Nat
  | .one d r k => lattice d k <<< r
  | .merge l r => l.mask ||| r.mask

def Rows.valid (anchor cutoff : Nat) : Rows → Bool
  | .one d r _ => decide (2 ≤ d ∧ d ≤ cutoff ∧ (anchor + r) % d = 0)
  | .merge l r => l.valid anchor cutoff && r.valid anchor cutoff

theorem Rows.sound {anchor cutoff n : Nat} (rows : Rows)
    (good : rows.valid anchor cutoff = true) (bit : rows.mask.testBit n = true) :
    HasSmallDivisor anchor cutoff n := by
  induction rows with
  | one d r k =>
    simp only [Rows.valid, decide_eq_true_eq] at good
    simp only [Rows.mask, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at bit
    have sum := Nat.dvd_add (Nat.dvd_of_mod_eq_zero good.2.2) (lattice_sound bit.2)
    have eq : anchor + r + (n - r) = anchor + n := by omega
    rw [eq] at sum
    exact ⟨d, good.1, good.2.1, sum⟩
  | merge l r hl hr =>
    simp only [Rows.valid, Bool.and_eq_true] at good
    simp only [Rows.mask, Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with left | right
    · exact hl good.1 left
    · exact hr good.2 right

def intervalMask (width : Nat) : Nat := (2 ^ width - 1) <<< 1

theorem Rows.covers {anchor cutoff width : Nat} (rows : Rows)
    (good : rows.valid anchor cutoff = true)
    (covered : rows.mask &&& intervalMask width = intervalMask width) :
    ∀ n, 1 ≤ n → n ≤ width → HasSmallDivisor anchor cutoff n := by
  intro n lo hi
  have wanted : (intervalMask width).testBit n = true := by
    simp only [intervalMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lo, by omega⟩
  have both := congrArg (fun v : Nat => v.testBit n) covered
  change (rows.mask &&& intervalMask width).testBit n = (intervalMask width).testBit n at both
  rw [Nat.testBit_and, wanted] at both
  simp only [Bool.and_eq_true] at both
  exact rows.sound good both.1

/-- A local bit certificate can be used as one interval in a larger cover. -/
theorem Rows.coversFrom (anchor offset cutoff width : Nat) (rows : Rows)
    (good : rows.valid (anchor + offset) cutoff = true)
    (covered : rows.mask &&& intervalMask width = intervalMask width) :
    ∀ n, offset + 1 ≤ n → n < offset + 1 + width → HasSmallDivisor anchor cutoff n := by
  intro n lo hi
  obtain ⟨d, hd, hc, divides⟩ :=
    rows.covers good covered (n - offset) (by omega) (by omega)
  have eq : anchor + offset + (n - offset) = anchor + n := by omega
  rw [eq] at divides
  exact ⟨d, hd, hc, divides⟩

#print axioms Rows.coversFrom
#print axioms lattice_sound
#print axioms Rows.sound
#print axioms Rows.covers

end W388BitCover
