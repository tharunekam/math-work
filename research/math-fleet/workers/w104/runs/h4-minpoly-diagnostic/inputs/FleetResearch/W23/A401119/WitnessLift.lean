import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Subfield
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem diffUnif_eq_of_frobenius_or_inverse_residue {t d r j : ℕ} (ht : 2 ≤ t)
    (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (h : d = (2 ^ j * r) % (2 ^ t - 1) ∨
      (d * r) % (2 ^ t - 1) = 2 ^ j) : diffUnif t d = diffUnif t r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod t r j (by omega) hr hd
  · have hfour : 4 ≤ 2 ^ t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hone : 2 ^ t % (2 ^ t - 1) = 1 := by
      have hp : Nat.ModEq (2 ^ t - 1) (2 ^ t) 1 := Nat.modEq_sub (by omega)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ t - 1)] using hp
    have hm : (d * (2 ^ (t - j) * r)) % (2 ^ t - 1) = 1 := by
      calc
        _ = ((d * r) * 2 ^ (t - j)) % (2 ^ t - 1) := by ac_rfl
        _ = (((d * r) % (2 ^ t - 1)) * 2 ^ (t - j)) % (2 ^ t - 1) :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ← pow_add, show j + (t - j) = t by omega, hone]
    exact (diffUnif_eq_of_mod_inverse t d (2 ^ (t - j) * r) (by omega) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hm).trans
        (diffUnif_frobenius t r (t - j))

theorem witness_lifts_through_subfield_symmetries {t n d r j w : ℕ}
    (ht : 2 ≤ t) (hn : n ≠ 0) (htn : t ∣ n) (hd : d ≠ 0)
    (hdmod : d % (2 ^ t - 1) ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (hc : d % (2 ^ t - 1) = (2 ^ j * r) % (2 ^ t - 1) ∨
      ((d % (2 ^ t - 1)) * r) % (2 ^ t - 1) = 2 ^ j) (hw : w ≤ diffUnif t r) :
    w ≤ diffUnif n d := by
  have hsym := diffUnif_eq_of_frobenius_or_inverse_residue ht hdmod hr hj hc
  have hsub := diffUnif_subfield_mod_le (by omega : t ≠ 0) hn htn d hd hdmod
  rw [hsym] at hsub
  exact hw.trans hsub

theorem finite_fiber_excludes_congruence_class {t n d r j : ℕ}
    (ht : 2 ≤ t) (hn : n ≠ 0) (htn : t ∣ n) (hd : d ≠ 0)
    (hdmod : d % (2 ^ t - 1) ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (hc : d % (2 ^ t - 1) = (2 ^ j * r) % (2 ^ t - 1) ∨
      ((d % (2 ^ t - 1)) * r) % (2 ^ t - 1) = 2 ^ j)
    (b : GaloisField 2 t) (hw : 6 ≤ (differenceFiber r 1 b).ncard) :
    6 ≤ diffUnif n d :=
  witness_lifts_through_subfield_symmetries ht hn htn hd hdmod hr hj hc
    (hw.trans (ncard_differenceFiber_le_diffUnif t r 1 b one_ne_zero))

end MathFleet.W23.A401119
