import Repeated41CatalogueCertificatesD20
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Repeated41TailCatalogueRootWitnessD20

namespace Repeated41FullBinaryOrderD20

open Repeated41CatalogueOrderD20 Repeated41Tail1913Certificates

/-- The original structural restrictions on *all* divisors of the odd half-exponent. -/
def LargeDivisors (u : ℕ) : Prop := ∀ d, d ∣ u → 2 ≤ d → 2657 ≤ d

private theorem one_iff (p x n : ℕ) :
    oneB p x n = true ↔ n < 2^40 ∧ (x : ZMod p)^n = 1 := by
  simp only [oneB, decide_eq_true_eq]
  by_cases h : n < 2^40
  · rw [powLoop_correct _ _ _ _ h]
    simp only [h, true_and, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]
  · exact ⟨fun a => (h a.1).elim, fun a => (h a.1).elim⟩

private theorem coprime_small {u a : ℕ} (lower : LargeDivisors u) (pos : 0 < a) (small : a < 2657) :
    u.Coprime a := by
  change Nat.gcd u a = 1
  have divides := Nat.gcd_dvd_left u a
  have le := Nat.le_of_dvd pos (Nat.gcd_dvd_right u a)
  have gp := Nat.gcd_pos_of_pos_right u pos
  by_contra ne
  have := lower _ divides (by omega)
  omega

/-- A split row has a small factor in the exponent certificate. -/
def splitIsSmall : Row → Bool
  | .split a _ => decide (2 ≤ a ∧ a < 2657)
  | _ => true

/-- Interpret the original order row at an arbitrary odd exponent subject to its divisor gap.
The only possible non-5 row forces the exceptional prime index to divide the full exponent. -/
theorem sound_full {p u : ℕ} (r : Row) (ok : valid p r = true) (small : splitIsSmall r = true)
    (odd : u % 2 = 1) (lower : LargeDivisors u) (factor : p ∣ 4 ^ u + 1) :
    p = 5 ∨ p = 4434496357 ∧ 369541363 ∣ u := by
  have root : (4 : ZMod p)^u = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (4^u+1) p).mpr factor
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have returns : (16 : ZMod p)^u = 1 := by
    rw [show (16 : ZMod p) = (4 : ZMod p)^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, root]
    norm_num
  have ord := orderOf_dvd_iff_pow_eq_one.mpr returns
  have nontriv (ne : 16 % p ≠ 1 % p) : orderOf (16 : ZMod p) ≠ 1 := by
    intro eq
    exact ne ((ZMod.natCast_eq_natCast_iff' 16 1 p).mp (by simpa using orderOf_eq_one_iff.mp eq))
  cases r with
  | two =>
    have eq : p = 2 := of_decide_eq_true ok
    subst p
    rw [show (4 : ZMod 2) = 0 by decide, zero_pow (by omega : u ≠ 0)] at root
    exact False.elim ((by decide : (0 : ZMod 2) ≠ -1) root)
  | five => exact Or.inl (of_decide_eq_true ok)
  | odd n =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, one_iff, Nat.cast_ofNat] at ok
    have neg : (-1 : ZMod p) ≠ 1 := by
      intro h
      have z : (2 : ZMod p) = 0 := by linear_combination -h
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ok.1.1
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z))
    have oddN : Odd n := Nat.odd_iff.mpr ok.1.2
    exact False.elim (neg (calc
      (-1 : ZMod p) = (-1)^n := oddN.neg_one_pow.symm
      _ = ((4 : ZMod p)^u)^n := by rw [root]
      _ = ((4 : ZMod p)^n)^u := by simp only [← pow_mul, Nat.mul_comm u n]
      _ = 1 := by rw [ok.2.2, one_pow]))
  | small n =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, one_iff, Nat.cast_ofNat] at ok
    have dn := orderOf_dvd_iff_pow_eq_one.mpr ok.2.2
    have pos := Nat.pos_of_dvd_of_pos dn ok.1.1
    have ne := nontriv ok.1.2.2
    have large := lower _ ord (by omega)
    have less := Nat.le_of_dvd ok.1.1 dn
    omega
  | split a b =>
    have bounds : 2 ≤ a ∧ a < 2657 := of_decide_eq_true small
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', one_iff, Nat.cast_ofNat] at ok
    obtain ⟨⟨⟨⟨_, _, hb⟩, _, both⟩, _⟩, notB⟩ := ok
    have cop := (coprime_small lower (by omega : 0 < a) bounds.2).of_dvd_left ord
    have db := cop.dvd_of_dvd_mul_left (orderOf_dvd_iff_pow_eq_one.mpr both)
    have good := (one_iff p 16 b).mpr ⟨hb, by simpa using orderOf_dvd_iff_pow_eq_one.mp db⟩
    rw [good] at notB
    contradiction
  | exceptional =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, one_iff, Nat.cast_ofNat] at ok
    rcases (Nat.dvd_prime Repeated41TailCatalogueRootWitnessD20.prime369541363).mp
        (orderOf_dvd_iff_pow_eq_one.mpr ok.2.2) with one | eq
    · exact False.elim ((nontriv ok.1.2) one)
    · exact Or.inr ⟨ok.1.1, eq ▸ ord⟩

#print axioms sound_full
end Repeated41FullBinaryOrderD20
