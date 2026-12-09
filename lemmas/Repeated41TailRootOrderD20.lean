import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Repeated41TailRootOrderD20

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

private theorem order_candidates (d m : ℕ) (hd : d = 2657 ∨ d = 2659)
    (hm : m ∣ 4 * d) : m ∣ 2 * d ∨ m ∣ 4 ∨ m = 4 * d := by
  rcases hd with rfl | rfl
  · have h := Nat.mem_divisors.mpr ⟨hm, by decide⟩
    have divisors : (4 * 2657 : ℕ).divisors = {1, 2, 4, 2657, 5314, 10628} := by decide +kernel
    rw [divisors] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h := Nat.mem_divisors.mpr ⟨hm, by decide⟩
    have divisors : (4 * 2659 : ℕ).divisors = {1, 2, 4, 2659, 5318, 10636} := by decide +kernel
    rw [divisors] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem two_ne_zero {p : ℕ} (hlarge : 15 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h))

/-- The residue of 2 has full order (4d) at every prime factor above 15. -/
theorem order_two_eq (d p : ℕ) (hd : d = 2657 ∨ d = 2659) (hp : p.Prime)
    (hlarge : 15 < p) (hdiv : p ∣ 4 ^ d + 1) : orderOf (2 : ZMod p) = 4 * d := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo := two_ne_zero hlarge
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    exact htwo (by linear_combination -h)
  have halfpow : (2 : ZMod p) ^ (2 * d) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) p).mpr hdiv
    push_cast at h
    rw [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num]
    exact eq_neg_of_add_eq_zero_left h
  have fullpow : (2 : ZMod p) ^ (4 * d) = 1 := by
    rw [show 4 * d = (2 * d) * 2 by omega, pow_mul, halfpow]
    norm_num
  rcases order_candidates d _ hd (orderOf_dvd_iff_pow_eq_one.mpr fullpow) with half | four | full
  · exact False.elim (hne (halfpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp half)))
  · have hfour := orderOf_dvd_iff_pow_eq_one.mp four
    have hz : (15 : ZMod p) = 0 := by linear_combination hfour
    exact False.elim (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 15) hlarge
      ((ZMod.natCast_eq_zero_iff 15 p).mp (by simpa only [Nat.cast_ofNat] using hz)))
  · exact full

/-- Each such prime is (1) modulo (4d). -/
theorem four_mul_dvd_prime_sub_one (d p : ℕ) (hd : d = 2657 ∨ d = 2659) (hp : p.Prime)
    (hlarge : 15 < p) (hdiv : p ∣ 4 ^ d + 1) : 4 * d ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo := two_ne_zero hlarge
  rw [← order_two_eq d p hd hp hlarge hdiv]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one htwo)

#print axioms order_two_eq
#print axioms four_mul_dvd_prime_sub_one

end Repeated41TailRootOrderD20
