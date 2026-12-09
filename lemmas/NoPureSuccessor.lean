import Init

/-!
# A prime divisor of the level-19 cofactor cannot end at a power of 257

The argument requires only the root congruence and divisibility. No
factorization or evaluation of the generalized Fermat number is used.
-/

namespace Repeated257.NoPureSuccessor

private theorem mul_residue {a b c m : Nat} (h : a % m = b % m) :
    a * c % m = b * c % m := by
  rw [Nat.mul_mod a c m, Nat.mul_mod b c m, h]

-- The quadratic term vanishes because 66048 = 512 * 129 and 262144 = 512².
private theorem lifted_square (s : Nat) :
    66049 ^ s % 262144 = (1 + 66048 * s) % 262144 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.pow_succ]
    calc
      _ = (1 + 66048 * s) * 66049 % 262144 := mul_residue ih
      _ = ((1 + 66048 * (s + 1)) + 262144 * (16641 * s)) % 262144 := by
        congr 1
        omega
      _ = _ := Nat.add_mul_mod_self_left _ _ _

private theorem pow_residue_one {a m : Nat} (hm : 1 < m) (h : a % m = 1) (k : Nat) :
    a ^ k % m = 1 := by
  rw [Nat.pow_mod a k m, h, Nat.one_pow, Nat.mod_eq_of_lt hm]

private theorem exponent_multiple {s r : Nat} (hr : r % 1048576 = 1)
    (hs : r + 1 = 2 * 257 ^ s) : 512 ∣ s := by
  have hrdiv := Nat.mod_add_div r 1048576
  have hres : 257 ^ s % 262144 = 1 := by
    have hrep : 257 ^ s = 1 + 262144 * (2 * (r / 1048576)) := by omega
    rw [hrep, Nat.add_mul_mod_self_left]
  have hsq := pow_residue_one (by decide : 1 < 262144) hres 2
  have hswap : (257 ^ s) ^ 2 = 66049 ^ s := by
    calc
      _ = 257 ^ (s * 2) := (Nat.pow_mul 257 s 2).symm
      _ = 257 ^ (2 * s) := by rw [Nat.mul_comm s]
      _ = (257 ^ 2) ^ s := Nat.pow_mul 257 2 s
      _ = _ := rfl
  rw [hswap, lifted_square] at hsq
  have hquot := Nat.mod_add_div (1 + 66048 * s) 262144
  -- Since 385 * 129 - 97 * 512 = 1, the quotient gives an explicit multiple of 512.
  refine ⟨385 * ((1 + 66048 * s) / 262144) - 97 * s, ?_⟩
  omega

private theorem square_residue_of_divisor {u r : Nat} (hu : 0 < u) (hr : 1 < r)
    (h : r ∣ u + 1) : u ^ 2 % r = 1 := by
  cases u with
  | zero => omega
  | succ k =>
    obtain ⟨d, hd⟩ := h
    have he : (k + 1) ^ 2 = 1 + (k + 1 + 1) * k := by
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [he, hd, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem period_obstruction {b k m s r : Nat} (hr : 1 < r)
    (hperiod : b ^ (k * m) % r = 1) (hs : k ∣ s)
    (hroot : r + 1 = 2 * b ^ s) : 2 ^ m % r = 1 := by
  obtain ⟨t, ht⟩ := hs
  have hprod : (b ^ s) ^ m % r = 1 := by
    have he : s * m = (k * m) * t := by rw [ht]; ac_rfl
    rw [← Nat.pow_mul, he, Nat.pow_mul]
    exact pow_residue_one hr hperiod t
  have hrone : (2 * b ^ s) % r = 1 := by
    rw [← hroot, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hpow := pow_residue_one hr hrone m
  rw [Nat.mul_pow, Nat.mul_mod, hprod, Nat.mul_one, Nat.mod_mod] at hpow
  exact hpow

private theorem block_bound {a b k m s : Nat} (hm : m = 4 * k) (hab : a ^ 4 ≤ b)
    (hb : 0 < b) (hs : k ≤ s) : a ^ m ≤ b ^ s := by
  rw [hm, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hab k) (Nat.pow_le_pow_right hb hs)

private theorem inside_successor {x y r : Nat} (hx : 1 < x) (hxy : x ≤ y)
    (h : r + 1 = 2 * y) : x < r := by omega

private theorem large_successor {b k m s r : Nat} (hr : 1 < r) (hs : k ∣ s)
    (hroot : r + 1 = 2 * b ^ s) (hm : m = 4 * k) (hb : 0 < b) (hbase : 2 ^ 4 ≤ b)
    (hmpos : m ≠ 0) : 2 ^ m < r := by
  have hspos : 0 < s := by
    by_cases h : s = 0
    · simp only [h, Nat.pow_zero, Nat.mul_one] at hroot
      omega
    · omega
  have hbound := block_bound hm hbase hb (Nat.le_of_dvd hspos hs)
  exact inside_successor (Nat.one_lt_pow hmpos (by decide : 1 < (2 : Nat))) hbound hroot

private theorem period_from_divisor {b r k m e : Nat} (hb : 0 < b) (hr : 1 < r)
    (hdiv : r ∣ b ^ e + 1) (hkm : k * m = e * 2) : b ^ (k * m) % r = 1 := by
  rw [hkm, Nat.pow_mul]
  exact square_residue_of_divisor (Nat.pow_pos hb) hr hdiv

private theorem contradict_root (b k m e s r : Nat) (hr : 1 < r) (hb : 0 < b)
    (hbase : 2 ^ 4 ≤ b) (hmpos : m ≠ 0) (hm : m = 4 * k) (hkm : k * m = e * 2)
    (hdiv : r ∣ b ^ e + 1) (hs : k ∣ s) (hroot : r + 1 = 2 * b ^ s) : False := by
  have hperiod := period_from_divisor hb hr hdiv hkm
  have hone := period_obstruction hr hperiod hs hroot
  have hlt := large_successor hr hs hroot hm hb hbase hmpos
  rw [Nat.mod_eq_of_lt hlt] at hone
  exact (Nat.ne_of_gt (Nat.one_lt_pow hmpos (by decide : 1 < (2 : Nat)))) hone

/-- The arithmetic obstruction applies even to a composite divisor satisfying
the same root congruence as a prime divisor of the odd cofactor. -/
theorem root_successor_not_pure {r : Nat} (hr : 1 < r) (hcong : r % 1048576 = 1)
    (hdiv : r ∣ 257 ^ (2 ^ 19 : Nat) + 1) (s : Nat) :
    r + 1 ≠ 2 * 257 ^ s := by
  intro hroot
  exact contradict_root 257 512 2048 (2 ^ 19) s r hr (by decide) (by decide) (by decide)
    (by decide) (by decide) hdiv (exponent_multiple hcong hroot) hroot

private theorem half_dvd_of_odd_pow {b : Nat} (hb : b % 2 = 1) (k : Nat) :
    (b ^ k + 1) / 2 ∣ b ^ k + 1 := by
  have h := pow_residue_one (by decide : 1 < 2) hb k
  exact ⟨2, by omega⟩

private theorem lift_from_half (b r k : Nat) (hb : b % 2 = 1)
    (h : r ∣ (b ^ k + 1) / 2) : r ∣ b ^ k + 1 :=
  Nat.dvd_trans h (half_dvd_of_odd_pow hb k)

private theorem contradict_half_root (b k m e s r : Nat) (hr : 1 < r) (hb : 0 < b)
    (hbase : 2 ^ 4 ≤ b) (hmpos : m ≠ 0) (hm : m = 4 * k) (hkm : k * m = e * 2)
    (hodd : b % 2 = 1) (hdiv : r ∣ (b ^ e + 1) / 2)
    (hs : k ∣ s) (hroot : r + 1 = 2 * b ^ s) : False :=
  contradict_root b k m e s r hr hb hbase hmpos hm hkm (lift_from_half b r e hodd hdiv) hs hroot

/-- The registered odd cofactor is half of the generalized Fermat number. -/
theorem cofactor_successor_not_pure {r : Nat} (hr : 1 < r) (hcong : r % 1048576 = 1)
    (hdiv : r ∣ (257 ^ (2 ^ 19 : Nat) + 1) / 2) (s : Nat) :
    r + 1 ≠ 2 * 257 ^ s := by
  intro hroot
  exact contradict_half_root 257 512 2048 (2 ^ 19) s r hr (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hdiv (exponent_multiple hcong hroot) hroot

end Repeated257.NoPureSuccessor
