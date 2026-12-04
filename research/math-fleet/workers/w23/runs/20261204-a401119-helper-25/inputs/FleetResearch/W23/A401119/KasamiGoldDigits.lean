import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FourDigits
import FleetResearch.W23.A401119.FourPeriod
import Mathlib

/-!
Digit incidence excluding collisions between a Kasami exponent and an inverse
Gold exponent. This is an arithmetic component of the canonical oeis-a401119
problem, attributed to @max-otc. All four-digit lists are actual residues.
-/

namespace MathFleet.W23.A401119

theorem kasami_gold_hist_lt_four {a b c d : ℕ} (hab : a ≠ b) (i : ℕ) :
    fourDigitHistogram [a, b, c, d] i < 4 := by
  simp only [fourDigitHistogram]
  split_ifs <;> omega

theorem kasami_gold_digit_contradiction {m a b s : ℕ} (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha : a < m) (hcop : Nat.Coprime a m) (hb0 : 0 < b) (hb : b < m) (hs : s < m)
    (he : Nat.ModEq (4 ^ m - 1)
      (([0, (2 * a) % m, b, (2 * a + b) % m].map (fun i : ℕ => 4 ^ i)).sum)
      (([a, (a + b) % m, s, s].map (fun i : ℕ => 4 ^ i)).sum)) : False := by
  let p := (2 * a) % m
  let c := (a + b) % m
  let r := (2 * a + b) % m
  have hm0 : 0 < m := by omega
  have hp : p < m := Nat.mod_lt _ hm0
  have hc : c < m := Nat.mod_lt _ hm0
  have hr : r < m := Nat.mod_lt _ hm0
  have hpcast : (p : ZMod m) = 2 * (a : ZMod m) := by
    dsimp only [p]
    rw [four_index_cast_mod, Nat.cast_mul, Nat.cast_ofNat]
  have hccast : (c : ZMod m) = (a : ZMod m) + (b : ZMod m) := by
    dsimp only [c]
    rw [four_index_cast_mod, Nat.cast_add]
  have hrcast : (r : ZMod m) = 2 * (a : ZMod m) + (b : ZMod m) := by
    dsimp only [r]
    rw [four_index_cast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hA : (a : ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt ha) (Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hB : (b : ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt hb) (Nat.le_of_dvd hb0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have htwo : 2 * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero (d := 2) hcop (by decide) (Nat.lt_of_lt_of_le (by decide : 2 < 5) hm)
  have hthree : 3 * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero (d := 3) hcop (by decide) (Nat.lt_of_lt_of_le (by decide : 3 < 5) hm)
  have hp0 : p ≠ 0 := by
    intro h
    apply htwo
    rw [← hpcast, h, Nat.cast_zero]
  have hac : a ≠ c := by
    intro h
    apply hB
    have hh : (a : ZMod m) = (c : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hccast] at hh
    linear_combination -hh
  have hrp : r ≠ p := by
    intro h
    apply hB
    have hh : (r : ZMod m) = (p : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hrcast, hpcast] at hh
    linear_combination hh
  have hrb : r ≠ b := by
    intro h
    apply htwo
    have hh : (r : ZMod m) = (b : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hrcast] at hh
    linear_combination hh
  have hx : ∀ i ∈ [0, p, b, r], i < m := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hy : ∀ i ∈ [a, c, s, s], i < m := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hh := four_power_multiset_rigidity [0, p, b, r] [a, c, s, s] hx hy
    (fun i _ => kasami_gold_hist_lt_four (Ne.symm hp0) i)
    (fun i _ => kasami_gold_hist_lt_four hac i)
    (by change 4 < 3 * m; omega) (by change 4 < 3 * m; omega) he
  by_cases hc0 : c = 0
  · have hneg : (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hccast, hc0, Nat.cast_zero]
    have hpb : p ≠ b := by
      intro h
      apply hthree
      have h' : (p : ZMod m) = (b : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast] at h'
      linear_combination h' + hneg
    have hr0 : r ≠ 0 := by
      intro h
      apply hA
      have h' : 2 * (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hrcast, h, Nat.cast_zero]
      linear_combination h' - hneg
    have hfreq := hh s hs
    simp only [fourDigitHistogram] at hfreq
    split_ifs at hfreq <;> omega
  · have hz := hh 0 hm0
    simp only [fourDigitHistogram] at hz
    have hs0 : s = 0 := by
      by_contra! hn
      split_ifs at hz <;> omega
    have hr0 : r = 0 := by
      by_contra! hn
      split_ifs at hz <;> omega
    have hpa : p ≠ a := by
      intro h
      apply hA
      have h' : (p : ZMod m) = (a : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast] at h'
      linear_combination h'
    have hpc : p ≠ c := by
      intro h
      apply hthree
      have h' : (p : ZMod m) = (c : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast, hccast] at h'
      have hrz : 2 * (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hrcast, hr0, Nat.cast_zero]
      linear_combination h' + hrz
    have hfreq := hh p hp
    simp only [fourDigitHistogram] at hfreq
    split_ifs at hfreq <;> omega

theorem kasami_gold_product_not_four_power {m a b : ℕ} (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha : a < m) (hcop : Nat.Coprime a m) (hb0 : 0 < b) (hb : b < m) (t : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1) ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ b + 1)) (2 ^ t) := by
  intro h
  let d : ℕ := 4 ^ (2 * a) - 4 ^ a + 1
  have hle : 4 ^ a ≤ 4 ^ (2 * a) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
  have hd : d + 4 ^ a = 4 ^ (2 * a) + 1 := by dsimp only [d]; omega
  have hfour (i : ℕ) : Nat.ModEq 3 (4 ^ i) 1 := by
    simpa only [one_pow] using (show Nat.ModEq 3 4 1 by decide).pow i
  have hd3 : Nat.ModEq 3 d 1 := by
    apply (hfour a).add_right_cancel
    rw [hd]
    exact (hfour (2 * a)).add_right 1
  have hg3 : Nat.ModEq 3 (4 ^ b + 1) 2 := (hfour b).add_right 1
  have hprod : Nat.ModEq 3 (d * (4 ^ b + 1)) 2 := by
    simpa only [one_mul] using hd3.mul hg3
  have ht3 : Nat.ModEq 3 (2 ^ t) 2 := (h.of_dvd (hfour m).symm.dvd').symm.trans hprod
  have htodd : t % 2 ≠ 0 := by
    intro ht
    have hte : 2 ^ t = 4 ^ (t / 2) := by
      calc
        2 ^ t = 2 ^ (2 * (t / 2)) := congrArg (fun i : ℕ => 2 ^ i) (by omega)
        _ = 4 ^ (t / 2) := by norm_num [pow_mul]
    rw [hte] at ht3
    exact (by decide : ¬ Nat.ModEq 3 1 2) ((hfour (t / 2)).symm.trans ht3)
  have hto : 2 ^ t = 2 * 4 ^ (t / 2) := by
    calc
      2 ^ t = 2 ^ (2 * (t / 2) + 1) := congrArg (fun i : ℕ => 2 ^ i) (by omega)
      _ = 2 * 4 ^ (t / 2) := by simp [pow_succ, pow_mul, Nat.mul_comm]
  let R := ZMod (4 ^ m - 1)
  let A : R := 4 ^ a
  let B : R := 4 ^ b
  have hpow : (4 : R) ^ (2 * a) = A ^ 2 := by rw [show 2 * a = a * 2 by omega, pow_mul]
  have hdz : (d : R) + A = A ^ 2 + 1 := by
    have hh := congrArg (fun i : ℕ => (i : R)) hd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow] using hh
  have hpz : (d : R) * (B + 1) = 2 * (4 : R) ^ (t / 2) := by
    change Nat.ModEq (4 ^ m - 1) (d * (4 ^ b + 1)) (2 ^ t) at h
    rw [hto] at h
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  apply kasami_gold_digit_contradiction hm ha0 ha hcop hb0 hb (Nat.mod_lt (t / 2) (by omega))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, four_power_cast_mod_index, add_zero]
  rw [pow_add (4 : R) (2 * a) b, pow_add (4 : R) a b, hpow]
  change 1 + (A ^ 2 + (B + A ^ 2 * B)) = A + (A * B + ((4 : R) ^ (t / 2) + (4 : R) ^ (t / 2)))
  linear_combination hpz - (B + 1) * hdz

end MathFleet.W23.A401119
