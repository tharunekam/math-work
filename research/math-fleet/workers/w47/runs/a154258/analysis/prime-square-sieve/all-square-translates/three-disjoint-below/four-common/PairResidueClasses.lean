import TwoSquareGaps
import Mathlib.Data.Nat.ModEq

namespace A154258.TwoSquareGaps

theorem residue_class (m : ℕ) : m^2%35=29 ↔
    m%35=8 ∨ m%35=13 ∨ m%35=22 ∨ m%35=27 := by
  have finite : ∀ a : Fin 35, a.val^2%35=29 ↔
      a.val=8 ∨ a.val=13 ∨ a.val=22 ∨ a.val=27 := by decide +kernel
  have h := finite ⟨m%35,Nat.mod_lt _ (by decide)⟩
  change (m%35)^2%35=29 ↔ _ at h
  simpa only [←Nat.pow_mod] using h

theorem no_pairs_mod35 {m p : ℕ} (lo : 13 ≤ m) (odd : Odd m) (r : m^2%35=29) :
    ¬(Witness (m^2+2) p ∧ Witness (m^2+11) p) ∧
    ¬(Witness (m^2+2) p ∧ Witness (m^2+27) p) := by
  have mod5 : m^2%5=4 := by
    have z := Nat.mod_mod_of_dvd (m^2) (by decide : 5 ∣ 35)
    rw [r] at z
    exact z.symm
  have mod7 : m^2%7=1 := by
    have z := Nat.mod_mod_of_dvd (m^2) (by decide : 7 ∣ 35)
    rw [r] at z
    exact z.symm
  have square := Nat.pow_le_pow_left lo 2
  constructor
  · intro both
    obtain ⟨prime,choices⟩ := (two_eleven m p odd).mp both
    have dv : 5 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases prime.eq_one_or_self_of_dvd 5 dv with one | self <;> omega
  · intro both
    obtain ⟨prime,eq⟩ := (two_twentyseven m p odd).mp both
    have dv : 7 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases prime.eq_one_or_self_of_dvd 7 dv with one | self <;> omega

#print axioms residue_class
#print axioms no_pairs_mod35
end A154258.TwoSquareGaps
