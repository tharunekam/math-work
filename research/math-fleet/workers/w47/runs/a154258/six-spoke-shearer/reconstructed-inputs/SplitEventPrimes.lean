import Mathlib

namespace A154258.SplitEvents

private theorem commutePowers {K : Type*} [Monoid K] (a : K) (m n : ℕ) :
    (a ^ m) ^ n = (a ^ n) ^ m := by
  calc
    (a ^ m) ^ n = a ^ (m * n) := (pow_mul a m n).symm
    _ = a ^ (n * m) := by rw [Nat.mul_comm m n]
    _ = (a ^ n) ^ m := pow_mul a n m

theorem power_ne_neg_one_of_odd_annihilator {K : Type*} [Field K]
    (hne : (-1 : K) ≠ 1) {g : K} {n : ℕ} (hn : Odd n)
    (hg : g ^ n = 1) (e : ℕ) : g ^ e ≠ -1 := by
  intro h
  apply hne
  calc
    (-1 : K) = (-1 : K) ^ n := hn.neg_one_pow.symm
    _ = (g ^ e) ^ n := by rw [h]
    _ = (g ^ n) ^ e := commutePowers g e n
    _ = 1 := by rw [hg, one_pow]

theorem binet_norm_ne_neg_one {K : Type*} [Field K] (hne : (-1 : K) ≠ 1)
    {a : K} {p n : ℕ} (hp : Odd p) (hn : Odd n) (hevent : (a ^ 2) ^ n = 1) :
    a ^ (p + 1) ≠ -1 := by
  have he : 2 * ((p + 1) / 2) = p + 1 := by
    obtain ⟨v, hv⟩ := hp
    omega
  have h := power_ne_neg_one_of_odd_annihilator hne hn hevent ((p + 1) / 2)
  rwa [← pow_mul, he] at h

theorem binet_frobenius_fixed {K : Type*} [Field K] (hne : (-1 : K) ≠ 1)
    {p n : ℕ} [ExpChar K p] {a : K} (hp : Odd p) (hn : Odd n)
    (hroot : a ^ 2 = a + 1) (hevent : (a ^ 2) ^ n = 1) : a ^ p = a := by
  have hconj : (a ^ p) ^ 2 = a ^ p + 1 := by
    calc
      (a ^ p) ^ 2 = (a ^ 2) ^ p := commutePowers a p 2
      _ = (a + 1) ^ p := congrArg (fun x : K => x ^ p) hroot
      _ = a ^ p + 1 := by rw [add_pow_expChar, one_pow]
  have hfactor : (a ^ p - a) * (a ^ p + a - 1) = 0 := by
    linear_combination hconj - hroot
  rcases mul_eq_zero.mp hfactor with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    apply binet_norm_ne_neg_one hne hp hn hevent
    rw [pow_succ]
    linear_combination a * h - hroot

theorem binet_order_dvd_pred {K : Type*} [Field K] (hne : (-1 : K) ≠ 1)
    {p n : ℕ} [ExpChar K p] {a : K} (hp : Odd p) (hn : Odd n)
    (hroot : a ^ 2 = a + 1) (hevent : (a ^ 2) ^ n = 1) :
    orderOf (a ^ 2) ∣ p - 1 := by
  have hfixed := binet_frobenius_fixed hne hp hn hroot hevent
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hroot
  have hindex : p - 1 + 1 = p := by
    obtain ⟨v, hv⟩ := hp
    omega
  have hpowers : a ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ ha
    calc
      a ^ (p - 1) * a = a ^ (p - 1 + 1) := (pow_succ a (p - 1)).symm
      _ = a ^ p := by rw [hindex]
      _ = 1 * a := by simpa using hfixed
  apply orderOf_dvd_of_pow_eq_one
  rw [commutePowers a 2 (p - 1), hpowers, one_pow]

end A154258.SplitEvents
