import Repeated41CatalogueCertificatesD20
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Finite multiplicative-order certificates for prime indices of binary roots. -/

namespace Repeated41CatalogueOrderD20

open Repeated41Tail1913Certificates

set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

private theorem oneB_iff (p x n : ℕ) :
    oneB p x n = true ↔ n < 2^40 ∧ (x : ZMod p)^n = 1 := by
  simp only [oneB, decide_eq_true_eq]
  by_cases h : n < 2^40
  · rw [powLoop_correct _ _ _ _ h]
    simp only [h, true_and, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]
  · exact ⟨fun a => (h a.1).elim, fun a => (h a.1).elim⟩

private theorem order_sixteen {p d : ℕ} (hd : d.Prime) (ne : 16 % p ≠ 1 % p)
    (root : (4 : ZMod p)^d = -1) : orderOf (16 : ZMod p) = d := by
  have hz : (16 : ZMod p) ≠ 1 := by
    intro h
    exact ne ((ZMod.natCast_eq_natCast_iff' 16 1 p).mp (by simpa using h))
  have done : (16 : ZMod p)^d = 1 := by
    rw [show (16 : ZMod p) = 4^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, root]
    norm_num
  rcases (Nat.dvd_prime hd).mp (orderOf_dvd_iff_pow_eq_one.mpr done) with h | h
  · exact False.elim (hz (orderOf_eq_one_iff.mp h))
  · exact h

/-- A checked row leaves just the prime 5 or the single exceptional index. -/
theorem sound (p d : ℕ) (r : Row) (ok : valid p r = true) (hd : d.Prime)
    (lo : 2657 ≤ d) (hdiv : p ∣ 4^d+1) (exceptionPrime : Nat.Prime 369541363) : p = 5 ∨ p = 4434496357 ∧ d = 369541363 := by
  have root : (4 : ZMod p)^d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (4^d+1) p).mpr hdiv
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  cases r with
  | two =>
    have eq : p = 2 := of_decide_eq_true ok
    subst p
    have h4 : (4 : ZMod 2) = 0 := by decide
    rw [h4, zero_pow (by omega : d ≠ 0)] at root
    exact False.elim ((by decide : (0 : ZMod 2) ≠ -1) root)
  | five => exact Or.inl (of_decide_eq_true ok)
  | odd n =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, oneB_iff, Nat.cast_ofNat] at ok
    have neg : (-1 : ZMod p) ≠ 1 := by
      intro h
      have z : (2 : ZMod p) = 0 := by linear_combination -h
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ok.1.1
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z))
    have odd : Odd n := Nat.odd_iff.mpr ok.1.2
    apply False.elim
    apply neg
    calc
      (-1 : ZMod p) = (-1)^n := odd.neg_one_pow.symm
      _ = ((4 : ZMod p)^d)^n := by rw [root]
      _ = ((4 : ZMod p)^n)^d := by simp only [← pow_mul, Nat.mul_comm d n]
      _ = 1 := by rw [ok.2.2, one_pow]
  | small n =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, oneB_iff, Nat.cast_ofNat] at ok
    have h := orderOf_dvd_iff_pow_eq_one.mpr ok.2.2
    rw [order_sixteen hd ok.1.2.2 root] at h
    have := Nat.le_of_dvd ok.1.1 h
    omega
  | split a b =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      oneB_iff, Nat.cast_ofNat] at ok
    obtain ⟨⟨⟨⟨ne, ha, hb⟩, _, hab⟩, na⟩, nb⟩ := ok
    have eq := order_sixteen hd ne root
    have h := orderOf_dvd_iff_pow_eq_one.mpr hab
    rw [eq] at h
    rcases hd.dvd_mul.mp h with h | h
    · have powa : (16 : ZMod p)^a = 1 := orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ h)
      have good := (oneB_iff p 16 a).mpr ⟨ha, by simpa using powa⟩
      exact False.elim (Bool.noConfusion (good.symm.trans na))
    · have powb : (16 : ZMod p)^b = 1 := orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ h)
      have good := (oneB_iff p 16 b).mpr ⟨hb, by simpa using powb⟩
      exact False.elim (Bool.noConfusion (good.symm.trans nb))
  | exceptional =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, oneB_iff, Nat.cast_ofNat] at ok
    have h := orderOf_dvd_iff_pow_eq_one.mpr ok.2.2
    rw [order_sixteen hd ok.1.2 root] at h
    rcases (Nat.dvd_prime exceptionPrime).mp h with h | h
    · omega
    · exact Or.inr ⟨ok.1.1, h⟩

#print axioms sound
end Repeated41CatalogueOrderD20
