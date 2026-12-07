import OMAStatements.S_mse_3336724
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace MathFleet.W864

/-- A divisor of a fourth power whose common primes with its cofactor
are confined to two and three belongs to one of sixteen quartic classes. -/
theorem sixteen_fourth_power_classes (t j k : ℕ) (ht : t ≠ 0) (hj : j ≠ 0)
    (hk : t * j = k ^ 4)
    (hcommon : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ j → p = 2 ∨ p = 3) :
    ∃ a b x : ℕ, a < 4 ∧ b < 4 ∧ 0 < x ∧ t = 2 ^ a * 3 ^ b * x ^ 4 := by
  classical
  let a := t.factorization 2 % 4
  let b := t.factorization 3 % 4
  let S := insert 2 (insert 3 t.factorization.support)
  let x := ∏ p ∈ S, p ^ (t.factorization p / 4)
  have hrem (p : ℕ) (h2 : p ≠ 2) (h3 : p ≠ 3) : t.factorization p % 4 = 0 := by
    by_cases hp : p.Prime
    · by_cases hpt : p ∣ t
      · have hpn : ¬ p ∣ j := fun h => (hcommon p hp hpt h).elim h2 h3
        have hval := congrArg (fun n : ℕ => n.factorization p) hk
        change (t * j).factorization p = (k ^ 4).factorization p at hval
        rw [Nat.factorization_mul ht hj, Nat.factorization_pow] at hval
        simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hval
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpt]
    · rw [Nat.factorization_eq_zero_of_not_prime t hp]
  have hsplit (p : ℕ) : p ^ (t.factorization p % 4) =
      (if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) := by
    by_cases h2 : p = 2
    · subst p
      simp [a]
    · by_cases h3 : p = 3
      · subst p
        simp [b]
      · simp [h2, h3, hrem p h2 h3]
  have hterm (p : ℕ) : p ^ t.factorization p =
      (if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) *
        (p ^ (t.factorization p / 4)) ^ 4 := by
    calc
      _ = p ^ (t.factorization p % 4 + t.factorization p / 4 * 4) := by
        congr 1
        omega
      _ = _ := by rw [pow_add, pow_mul, hsplit]
  have hfull : (∏ p ∈ S, p ^ t.factorization p) = t := by
    calc
      _ = ∏ p ∈ t.factorization.support, p ^ t.factorization p := by
        symm
        apply Finset.prod_subset
        · intro p hp
          simp [S, hp]
        · intro p _ hp
          have hz : t.factorization p = 0 := by
            by_contra h
            exact hp (Finsupp.mem_support_iff.mpr h)
          simp [hz]
      _ = t := Nat.prod_factorization_pow_eq_self ht
  have htwo : (∏ p ∈ S, (if p = 2 then 2 ^ a else 1)) = 2 ^ a := by
    rw [Finset.prod_ite_eq' S 2 (fun _ => 2 ^ a)]
    simp [S]
  have hthree : (∏ p ∈ S, (if p = 3 then 3 ^ b else 1)) = 3 ^ b := by
    rw [Finset.prod_ite_eq' S 3 (fun _ => 3 ^ b)]
    simp [S]
  have hresult : t = 2 ^ a * 3 ^ b * x ^ 4 := by
    calc
      t = ∏ p ∈ S, p ^ t.factorization p := hfull.symm
      _ = ∏ p ∈ S, ((if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) *
          (p ^ (t.factorization p / 4)) ^ 4) := Finset.prod_congr rfl (fun p _ => hterm p)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, htwo, hthree, Finset.prod_pow]
  have hx : 0 < x := by
    by_contra! hz
    have hzero : x = 0 := by omega
    simp [hzero] at hresult
    exact ht hresult
  exact ⟨a, b, x, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hx, hresult⟩


private theorem cancel_fourth (c y v : ℕ) (hc : 0 < c) (h : y ^ 4 = c ^ 4 * v) :
    ∃ w : ℕ, w ^ 4 = v := by
  have hd : c ^ 4 ∣ y ^ 4 := ⟨v, h⟩
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp hd
  refine ⟨w, Nat.mul_left_cancel (show 0 < c ^ 4 by positivity) ?_⟩
  simpa only [hw, mul_pow] using h

private theorem consecutive_square_gap (z w : ℕ) (h1 : z ^ 2 < w ^ 4)
    (h2 : w ^ 4 < (z + 1) ^ 2) : False := by
  have hid : (w ^ 2) ^ 2 = w ^ 4 := by ring
  by_cases h : w ^ 2 ≤ z
  · have hl : (w ^ 2) ^ 2 ≤ z ^ 2 := by gcongr
    omega
  · have hs : z + 1 ≤ w ^ 2 := by omega
    have hu : (z + 1) ^ 2 ≤ (w ^ 2) ^ 2 := by gcongr
    omega

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem class_1 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 36 + 396 * x ^ 4 + 1296 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (36 + 396 * x ^ 4 + 1296 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  have hu : 0 < x ^ 4 := by positivity
  apply consecutive_square_gap (36 * x ^ 4 + 5) w
  · nlinarith only [hw, hu]
  · nlinarith only [hw, hu]

private theorem bad_3 : ∀ x w : ZMod 16, w ^ 4 ≠ 108 + 3564 * x ^ 4 + 34992 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_3 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 108 + 3564 * x ^ 4 + 34992 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (108 + 3564 * x ^ 4 + 34992 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  apply bad_3 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_9 : ∀ x w : ZMod 64, w ^ 4 ≠ 4 + 396 * x ^ 4 + 11664 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_9 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 324 + 32076 * x ^ 4 + 944784 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (4 + 396 * x ^ 4 + 11664 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_9 (x : ZMod 64) (w : ZMod 64)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 64)) hw

private theorem bad_27 : ∀ x w : ZMod 16, w ^ 4 ≠ 12 + 3564 * x ^ 4 + 314928 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_27 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 972 + 288684 * x ^ 4 + 25509168 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (12 + 3564 * x ^ 4 + 314928 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_27 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_2 : ∀ x w : ZMod 16, w ^ 4 ≠ 72 + 1584 * x ^ 4 + 10368 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_2 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 72 + 1584 * x ^ 4 + 10368 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (72 + 1584 * x ^ 4 + 10368 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  apply bad_2 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_6 : ∀ x w : ZMod 16, w ^ 4 ≠ 216 + 14256 * x ^ 4 + 279936 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_6 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 216 + 14256 * x ^ 4 + 279936 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (216 + 14256 * x ^ 4 + 279936 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  apply bad_6 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_18 : ∀ x w : ZMod 16, w ^ 4 ≠ 8 + 1584 * x ^ 4 + 93312 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_18 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 648 + 128304 * x ^ 4 + 7558272 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (8 + 1584 * x ^ 4 + 93312 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_18 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_54 : ∀ x w : ZMod 16, w ^ 4 ≠ 24 + 14256 * x ^ 4 + 2519424 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_54 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 1944 + 1154736 * x ^ 4 + 204073344 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (24 + 14256 * x ^ 4 + 2519424 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_54 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_4 : ∀ x w : ZMod 16, w ^ 4 ≠ 9 + 396 * x ^ 4 + 5184 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_4 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 144 + 6336 * x ^ 4 + 82944 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (9 + 396 * x ^ 4 + 5184 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_4 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_12 : ∀ x w : ZMod 4, w ^ 4 ≠ 27 + 3564 * x ^ 4 + 139968 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_12 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 432 + 57024 * x ^ 4 + 2239488 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (27 + 3564 * x ^ 4 + 139968 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_12 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem class_36 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 1296 + 513216 * x ^ 4 + 60466176 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (1 + 396 * x ^ 4 + 46656 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  have hu : 0 < x ^ 4 := by positivity
  apply consecutive_square_gap (216 * x ^ 4) w
  · nlinarith only [hw, hu]
  · nlinarith only [hw, hu]

private theorem bad_108 : ∀ x w : ZMod 4, w ^ 4 ≠ 3 + 3564 * x ^ 4 + 1259712 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_108 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 3888 + 4618944 * x ^ 4 + 1632586752 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (3 + 3564 * x ^ 4 + 1259712 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  apply bad_108 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_8 : ∀ x w : ZMod 4, w ^ 4 ≠ 18 + 1584 * x ^ 4 + 41472 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_8 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 288 + 25344 * x ^ 4 + 663552 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (18 + 1584 * x ^ 4 + 41472 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_8 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_24 : ∀ x w : ZMod 4, w ^ 4 ≠ 54 + 14256 * x ^ 4 + 1119744 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_24 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 864 + 228096 * x ^ 4 + 17915904 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (54 + 14256 * x ^ 4 + 1119744 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_24 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_72 : ∀ x w : ZMod 4, w ^ 4 ≠ 2 + 1584 * x ^ 4 + 373248 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_72 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 2592 + 2052864 * x ^ 4 + 483729408 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (2 + 1584 * x ^ 4 + 373248 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  apply bad_72 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_216 : ∀ x w : ZMod 4, w ^ 4 ≠ 6 + 14256 * x ^ 4 + 10077696 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_216 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 7776 + 18475776 * x ^ 4 + 13060694016 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (6 + 14256 * x ^ 4 + 10077696 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  apply bad_216 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

/-- No member of the original three-factor Chernick family is one more
than a fourth power, even when the displayed factors may be composite. -/
theorem three_factor_chernick_exclusion (t k : ℕ) (ht : 0 < t) :
    (6 * t + 1) * (12 * t + 1) * (18 * t + 1) ≠ k ^ 4 + 1 := by
  intro he
  let J := 36 + t * (396 + 1296 * t)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hprod : t * J = k ^ 4 := by
    have hpoly : (6*t+1)*(12*t+1)*(18*t+1) = t * J + 1 := by dsimp [J]; ring
    omega
  have hcommon (p : ℕ) (hp : p.Prime) (hpt : p ∣ t) (hpJ : p ∣ J) : p = 2 ∨ p = 3 := by
    have hterm : p ∣ t * (396 + 1296*t) := dvd_mul_of_dvd_left hpt _
    have h36 : p ∣ 36 := (Nat.dvd_add_iff_left hterm).mpr hpJ
    have hup : p ≤ 36 := Nat.le_of_dvd (by decide) h36
    interval_cases p <;> norm_num at *
  obtain ⟨a,b,x,ha,hb,hx,hparam⟩ := sixteen_fourth_power_classes t J k
    (Nat.ne_of_gt ht) (Nat.ne_of_gt hJ) hprod hcommon
  let s := 2 ^ a * 3 ^ b
  have hdiv : x ^ 4 ∣ t := ⟨s, by rw [hparam]; dsimp [s]; ring⟩
  have hd : x ^ 4 ∣ k ^ 4 := hprod ▸ dvd_mul_of_dvd_left hdiv J
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp hd
  have hY : y ^ 4 = 36*s + 396*s^2*x^4 + 1296*s^3*(x^4)^2 := by
    apply Nat.mul_left_cancel (show 0 < x ^ 4 by positivity)
    calc
      x ^ 4 * y ^ 4 = (x*y)^4 := (mul_pow x y 4).symm
      _ = t * J := by rw [←hy, hprod]
      _ = _ := by dsimp [J,s]; rw [hparam]; ring
  interval_cases a <;> interval_cases b
  · apply class_1 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_3 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_9 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_27 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_2 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_6 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_18 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_54 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_4 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_12 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_36 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_108 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_8 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_24 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_72 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_216 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring

end MathFleet.W864
