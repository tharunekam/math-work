import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OddDescent
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem phi25_power_reduce (z : K) (hz : z ^ 25 = 1) (i j : ℕ) :
    (z ^ i) ^ (2 ^ j) = z ^ ((i * 2 ^ j) % 25) := by
  rw [← pow_mul]
  apply pow_eq_pow_of_modEq _ hz
  simp only [Nat.ModEq, Nat.mod_mod]

theorem exists_phi25_root :
    ∃ z : GaloisField 2 20, z ^ 25 = 1 ∧ z ^ 20 + z ^ 15 + z ^ 10 + z ^ 5 + 1 = 0 := by
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard
    (α := (GaloisField 2 20)ˣ)).mp inferInstance
  have hdiv : 25 ∣ orderOf v := by
    rw [hv, Nat.card_units, GaloisField.card 2 20 (by decide : (20 : ℕ) ≠ 0)]
    decide
  have hpos : orderOf v ≠ 0 := by rw [hv]; exact Nat.card_pos.ne'
  let u := v ^ (orderOf v / 25)
  have hu : orderOf u = 25 := orderOf_pow_orderOf_div hpos hdiv
  let z : GaloisField 2 20 := u
  have h25 : u ^ 25 = 1 := by rw [← hu, pow_orderOf_eq_one]
  have hz25 : z ^ 25 = 1 := by
    simpa only [z, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun y : (GaloisField 2 20)ˣ => (y : GaloisField 2 20)) h25
  have h5 : z ^ 5 ≠ 1 := by
    intro he
    have hunit : u ^ 5 = 1 := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using he)
    have hd := orderOf_dvd_of_pow_eq_one hunit
    rw [hu] at hd
    norm_num at hd
  refine ⟨z, hz25, ?_⟩
  have h : (z ^ 5 - 1) * (z ^ 20 + z ^ 15 + z ^ 10 + z ^ 5 + 1) = 0 := by
    calc
      _ = z ^ 25 - 1 := by ring
      _ = 0 := by rw [hz25, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h5)

theorem kasami_output_from_frobenius {d k : ℕ} (x b A B : K)
    (hx : x ≠ 0) (hxp : x + 1 ≠ 0) (hd : d + 2 ^ k = 2 ^ (2 * k) + 1)
    (hA : x ^ (2 ^ k) = A) (hB : x ^ (2 ^ (2 * k)) = B)
    (hv : (B + 1) * (x + 1) * A + (B * x) * (A + 1) = b * (A * (A + 1))) :
    (x + 1) ^ d + x ^ d = b := by
  have hxv : x ^ d * x ^ (2 ^ k) = B * x := by rw [← pow_add, hd, pow_succ, hB]
  have hxpv : (x + 1) ^ d * (x + 1) ^ (2 ^ k) = (B + 1) * (x + 1) := by
    rw [← pow_add, hd, pow_succ, add_pow_char_pow, one_pow, hB]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (2 ^ k) hx) (pow_ne_zero (2 ^ k) hxp))
  calc
    _ = ((x + 1) ^ d * (x + 1) ^ (2 ^ k)) * x ^ (2 ^ k) +
          (x ^ d * x ^ (2 ^ k)) * (x + 1) ^ (2 ^ k) := by ring
    _ = _ := by
      rw [hxv, hxpv, add_pow_char_pow, one_pow, hA]
      exact hv

theorem four_lt_diffUnif_twenty_13 : 4 < diffUnif 20 13 := by
  obtain ⟨z, hz, hphi⟩ := exists_phi25_root
  have hchar : (2 : GaloisField 2 20) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 20))
  let x := (z ^ 1 + z ^ 6 + z ^ 9 + z ^ 14 + z ^ 15)
  let b := (z ^ 0 + z ^ 15)
  have hbword : b ^ (2 ^ 4) = (z ^ 0 + z ^ 15) := by
    calc
      _ = (z ^ 0 + z ^ 15) := by
        unfold b
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by ring
  have hx16 : x ^ (2 ^ 4) = (z ^ 1 + z ^ 4 + z ^ 6 + z ^ 9 + z ^ 11 + z ^ 14 + z ^ 15) := by
    calc
      _ = (z ^ 16 + z ^ 21 + z ^ 19 + z ^ 24 + z ^ 15) := by
        unfold x
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by linear_combination (z ^ 4 + z) * hphi + (-z ^ 14 - z ^ 11 - z ^ 9 - z ^ 6 - z ^ 4 - z) * hchar
  have hout : x ^ (2 ^ 4) ≠ x := by
    intro he
    have hp : ((z ^ 1 + z ^ 4 + z ^ 6 + z ^ 9 + z ^ 11 + z ^ 14 + z ^ 15) - x) * (z ^ 0 + z ^ 1 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 + z ^ 12 + z ^ 13 + z ^ 17) = 1 := by
      dsimp only [x]
      linear_combination (z ^ 8 + z ^ 4 + 2 * z + 1) * hphi + (z ^ 17 + z ^ 12 - z ^ 6 - z - 1) * hchar
    rw [← hx16, he, sub_self, zero_mul] at hp
    exact zero_ne_one hp
  have hx0 : x ≠ 0 := by
    intro he
    apply hout
    rw [he, zero_pow (by decide : 2 ^ 4 ≠ 0)]
  have hxp : x + 1 ≠ 0 := by
    intro he
    have hx1 : x = 1 := CharTwo.add_eq_zero.mp he
    exact hout (by rw [hx1, one_pow])
  have hxA : x ^ (2 ^ 2) = (z ^ 6 + z ^ 9 + z ^ 10 + z ^ 11 + z ^ 14 + z ^ 19) := by
    calc
      _ = (z ^ 4 + z ^ 24 + z ^ 11 + z ^ 6 + z ^ 10) := by
        unfold x
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by linear_combination (z ^ 4) * hphi + (-z ^ 19 - z ^ 14 - z ^ 9) * hchar
  have hder : (x + 1) ^ 13 + x ^ 13 = b := by
    apply kasami_output_from_frobenius (k := 2) x b (z ^ 6 + z ^ 9 + z ^ 10 + z ^ 11 + z ^ 14 + z ^ 19) (z ^ 1 + z ^ 4 + z ^ 6 + z ^ 9 + z ^ 11 + z ^ 14 + z ^ 15) hx0 hxp
      (by decide) hxA hx16
    dsimp only [x, b]
    linear_combination (-z ^ 33 + 2 * z ^ 29 + 3 * z ^ 28 + 2 * z ^ 27 + 3 * z ^ 23 + 4 * z ^ 22 + 2 * z ^ 21 + 8 * z ^ 20 + 12 * z ^ 19 + 4 * z ^ 18 + 5 * z ^ 17 + 4 * z ^ 16 + 7 * z ^ 15 + 11 * z ^ 14 + 3 * z ^ 12 + 10 * z ^ 11 + 3 * z ^ 10 + 6 * z ^ 9 + z ^ 7 + 14 * z ^ 6 - z ^ 5 - 4 * z ^ 4 + 6 * z ^ 3 - 3 * z ^ 2 - 4 * z - 4) * hphi + (-7 * z ^ 19 + z ^ 18 - 4 * z ^ 16 + 3 * z ^ 15 - 5 * z ^ 14 + z ^ 13 + 3 * z ^ 12 - 7 * z ^ 11 + 4 * z ^ 10 - z ^ 9 - 2 * z ^ 8 + 3 * z ^ 7 - 5 * z ^ 6 + 3 * z ^ 5 + 2 * z ^ 4 - 3 * z ^ 3 + 2 * z ^ 2 + 2 * z + 2) * hchar
  exact diffUnif_gt_four_of_odd_descent_witness (n := 20) (e := 4) (m := 5)
    (by decide) (by decide) (by decide) b x hbword hder hout

theorem four_lt_diffUnif_twenty_4033 : 4 < diffUnif 20 4033 := by
  obtain ⟨z, hz, hphi⟩ := exists_phi25_root
  have hchar : (2 : GaloisField 2 20) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 20))
  let x := (z ^ 2 + z ^ 7 + z ^ 8 + z ^ 13 + z ^ 15)
  let b := (z ^ 0 + z ^ 15)
  have hbword : b ^ (2 ^ 4) = (z ^ 0 + z ^ 15) := by
    calc
      _ = (z ^ 0 + z ^ 15) := by
        unfold b
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by ring
  have hx16 : x ^ (2 ^ 4) = (z ^ 3 + z ^ 7 + z ^ 8 + z ^ 12 + z ^ 15) := by
    calc
      _ = (z ^ 7 + z ^ 12 + z ^ 3 + z ^ 8 + z ^ 15) := by
        unfold x
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by ring
  have hout : x ^ (2 ^ 4) ≠ x := by
    intro he
    have hp : ((z ^ 3 + z ^ 7 + z ^ 8 + z ^ 12 + z ^ 15) - x) * (z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7) = 1 := by
      dsimp only [x]
      linear_combination (-1) * hphi + (z ^ 15 + z ^ 10) * hchar
    rw [← hx16, he, sub_self, zero_mul] at hp
    exact zero_ne_one hp
  have hx0 : x ≠ 0 := by
    intro he
    apply hout
    rw [he, zero_pow (by decide : 2 ^ 4 ≠ 0)]
  have hxp : x + 1 ≠ 0 := by
    intro he
    have hx1 : x = 1 := CharTwo.add_eq_zero.mp he
    exact hout (by rw [hx1, one_pow])
  have hxA : x ^ (2 ^ 6) = (z ^ 7 + z ^ 8 + z ^ 10 + z ^ 12 + z ^ 13 + z ^ 18) := by
    calc
      _ = (z ^ 3 + z ^ 23 + z ^ 12 + z ^ 7 + z ^ 10) := by
        unfold x
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by linear_combination (z ^ 3) * hphi + (-z ^ 18 - z ^ 13 - z ^ 8) * hchar
  have hxB : x ^ (2 ^ 12) = (z ^ 2 + z ^ 3 + z ^ 7 + z ^ 8 + z ^ 12 + z ^ 13 + z ^ 15) := by
    calc
      _ = (z ^ 17 + z ^ 22 + z ^ 18 + z ^ 23 + z ^ 15) := by
        unfold x
        simp only [add_pow_char_pow, phi25_power_reduce z hz]
        norm_num
      _ = _ := by linear_combination (z ^ 3 + z ^ 2) * hphi + (-z ^ 13 - z ^ 12 - z ^ 8 - z ^ 7 - z ^ 3 - z ^ 2) * hchar
  have hder : (x + 1) ^ 4033 + x ^ 4033 = b := by
    apply kasami_output_from_frobenius (k := 6) x b (z ^ 7 + z ^ 8 + z ^ 10 + z ^ 12 + z ^ 13 + z ^ 18) (z ^ 2 + z ^ 3 + z ^ 7 + z ^ 8 + z ^ 12 + z ^ 13 + z ^ 15) hx0 hxp
      (by decide) hxA hxB
    dsimp only [x, b]
    linear_combination (-z ^ 31 + 2 * z ^ 28 + 3 * z ^ 26 + 2 * z ^ 24 + 2 * z ^ 22 + 3 * z ^ 21 + 8 * z ^ 20 + 5 * z ^ 19 + 12 * z ^ 18 + 4 * z ^ 17 + 4 * z ^ 16 + 7 * z ^ 15 + 7 * z ^ 14 + 11 * z ^ 13 + 10 * z ^ 12 + 2 * z ^ 11 + 3 * z ^ 10 + 5 * z ^ 9 + 6 * z ^ 8 + 14 * z ^ 7 + 2 * z ^ 6 - z ^ 5 - 5 * z ^ 4 - 4 * z ^ 3 - 4 * z ^ 2 + 4 * z - 4) * hphi + (-2 * z ^ 19 - 7 * z ^ 18 - 4 * z ^ 17 - z ^ 16 + 3 * z ^ 15 - 5 * z ^ 13 - 7 * z ^ 12 - 2 * z ^ 11 + 4 * z ^ 10 + 2 * z ^ 9 - z ^ 8 - 5 * z ^ 7 - 3 * z ^ 6 + 3 * z ^ 5 + 3 * z ^ 4 + 2 * z ^ 3 + 2 * z ^ 2 - 2 * z + 2) * hchar
  exact diffUnif_gt_four_of_odd_descent_witness (n := 20) (e := 4) (m := 5)
    (by decide) (by decide) (by decide) b x hbword hder hout

end MathFleet.W23.A401119
