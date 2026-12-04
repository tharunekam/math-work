import FermatCore
import Mathlib.FieldTheory.Finite.Basic

/-!
# Soundness of guarded Fermat compositeness witnesses

The executable definitions and kernel computations are in `FermatCore`.
This module proves that a successful guarded Fermat witness excludes primality,
using Mathlib's Fermat little theorem. Failure of the filter is inconclusive.
-/

set_option autoImplicit false

namespace Row6.FermatComposite

/-- No prime is rejected by a guarded Fermat witness. -/
theorem no_false_composite (a p : Nat) (hp : p.Prime) :
    fermatWitness a p = false := by
  unfold fermatWitness
  by_cases hlow : 1 < a
  · by_cases hhigh : a < p
    · have hcoprime : a.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_one.trans hlow) hhigh)).symm
      have hmod : a ^ (p - 1) % p = 1 % p :=
        Nat.ModEq.pow_card_sub_one_eq_one hp hcoprime
      have hpow : a ^ (p - 1) % p = 1 :=
        hmod.trans (Nat.mod_eq_of_lt hp.one_lt)
      simp [hlow, hhigh, fastModPow_eq, hpow]
    · simp [hhigh]
  · simp [hlow]

theorem fermatWitness_sound {a p : Nat} (h : fermatWitness a p = true) :
    ¬ p.Prime := by
  intro hp
  rw [no_false_composite a p hp] at h
  contradiction

theorem composite235_no_false_composite (p : Nat) (hp : p.Prime) :
    composite235 p = false := by
  simp [composite235, no_false_composite 2 p hp,
    no_false_composite 3 p hp, no_false_composite 5 p hp]

theorem composite235_sound {p : Nat} (h : composite235 p = true) :
    ¬ p.Prime := by
  intro hp
  rw [composite235_no_false_composite p hp] at h
  contradiction

theorem not_prime_2047 : ¬ Nat.Prime 2047 :=
  fermatWitness_sound base_three_detects_2047

end Row6.FermatComposite

#print axioms Row6.FermatComposite.no_false_composite
#print axioms Row6.FermatComposite.fermatWitness_sound
#print axioms Row6.FermatComposite.composite235_no_false_composite
#print axioms Row6.FermatComposite.composite235_sound
#print axioms Row6.FermatComposite.not_prime_2047
