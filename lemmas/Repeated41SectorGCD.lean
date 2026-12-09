module
prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

/-! Common divisors of odd, coprime-index sectors of a binary unitary root. -/

public section

namespace Repeated41SectorGCD

private theorem pow_congr {x y m : Nat} (h : x % m = y % m) (k : Nat) :
    x ^ k % m = y ^ k % m := by
  rw [Nat.pow_mod x, Nat.pow_mod y, h]

private theorem mul_congr_right (x : Nat) {u v m : Nat} (h : u % m = v % m) :
    (x * u) % m = (x * v) % m := by
  rw [Nat.mul_mod x u, Nat.mul_mod x v, h]

/-- Euclid's algorithm preserves every common exponent at which a power is one. -/
private theorem one_at_gcd (x m r s : Nat)
    (hr : x ^ r % m = 1 % m) (hs : x ^ s % m = 1 % m) :
    x ^ (Nat.gcd r s) % m = 1 % m := by
  induction r, s using Nat.gcd.induction with
  | H0 s => simpa only [Nat.gcd_zero_left] using hs
  | H1 r s _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hr
    have hb : (x ^ r) ^ (s / r) % m = 1 % m := by
      simpa only [Nat.one_pow] using pow_congr hr (s / r)
    calc
      x ^ (s % r) % m = (x ^ (s % r) * 1) % m := by rw [Nat.mul_one]
      _ = (x ^ (s % r) * ((x ^ r) ^ (s / r))) % m :=
        mul_congr_right _ hb.symm
      _ = x ^ s % m := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
      _ = 1 % m := hs

private theorem square_congr_one {x m : Nat} (hx : 0 < x) (h : m ∣ x + 1) :
    x * x % m = 1 % m := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  have heq : (z + 1) * (z + 1) = z * ((z + 1) + 1) + 1 := by
    simp only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc]
  obtain ⟨k, hk⟩ := Nat.dvd_mul_left_of_dvd h z
  rw [heq, hk, Nat.mul_add_mod]

private theorem sixteen_congr {r m : Nat} (h : m ∣ 4 ^ r + 1) :
    16 ^ r % m = 1 % m := by
  have e : 16 ^ r = 4 ^ r * 4 ^ r := by
    change (4 ^ 2) ^ r = 4 ^ r * 4 ^ r
    rw [← Nat.pow_mul, Nat.mul_comm 2 r, Nat.pow_mul, Nat.pow_two]
  rw [e]
  exact square_congr_one (Nat.pow_pos_iff.mpr (Or.inl (by decide))) h

/-- Each odd-indexed sector contains a factor of five. -/
theorem five_dvd {r : Nat} (ho : r % 2 = 1) : 5 ∣ 4 ^ r + 1 := by
  have hr : r = 2 * (r / 2) + 1 := by omega
  have hp : (4 ^ 2) ^ (r / 2) % 5 = 1 % 5 := by
    simpa only [Nat.one_pow] using pow_congr (x := 4 ^ 2) (y := 1) (m := 5) (by decide) (r / 2)
  have hx : 4 ^ r % 5 = 4 % 5 := by
    calc
      4 ^ r % 5 = (4 * ((4 ^ 2) ^ (r / 2))) % 5 := by
        conv => lhs; rw [hr]
        rw [Nat.pow_add_one', Nat.pow_mul]
      _ = (4 * 1) % 5 := mul_congr_right 4 hp
      _ = 4 % 5 := rfl
  exact Nat.dvd_of_mod_eq_zero (Nat.add_mod_eq_add_mod_right 1 hx)

/-- The full common part of two sectors at coprime odd indices is exactly five. -/
theorem sector_gcd {r s : Nat} (hr : r % 2 = 1) (hs : s % 2 = 1)
    (hc : Nat.gcd r s = 1) : Nat.gcd (4 ^ r + 1) (4 ^ s + 1) = 5 := by
  let g := Nat.gcd (4 ^ r + 1) (4 ^ s + 1)
  have hd : g ∣ 4 ^ r + 1 := Nat.gcd_dvd_left _ _
  have he : g ∣ 4 ^ s + 1 := Nat.gcd_dvd_right _ _
  have hg := one_at_gcd 16 g r s (sixteen_congr hd) (sixteen_congr he)
  rw [hc, Nat.pow_one] at hg
  have h15 : g ∣ 15 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hg)
  have h5 : 5 ∣ g := Nat.dvd_gcd (five_dvd hr) (five_dvd hs)
  have h3 : ¬ 3 ∣ g := by
    intro hh
    have ha := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hh hd)
    have hb : 4 ^ r % 3 = 1 % 3 := by
      simpa only [Nat.one_pow] using pow_congr (x := 4) (y := 1) (m := 3) (by decide) r
    have h2 := Nat.add_mod_eq_add_mod_right 1 hb
    omega
  have small : g < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h15)
  have pos : 0 < g := Nat.pos_of_dvd_of_pos h15 (by decide)
  obtain ⟨k, hk⟩ := h5
  have possibilities : g = 5 ∨ g = 10 ∨ g = 15 := by omega
  rcases possibilities with e | e | e
  · exact e
  · rw [e] at h15
    exact False.elim ((by decide : ¬ 10 ∣ 15) h15)
  · rw [e] at h3
    exact False.elim (h3 (by decide))

/-- Removing one factor of five makes the two ordinary sectors coprime. -/
theorem stripped_gcd {r s : Nat} (hr : r % 2 = 1) (hs : s % 2 = 1)
    (hc : Nat.gcd r s = 1) : Nat.gcd ((4 ^ r + 1) / 5) ((4 ^ s + 1) / 5) = 1 := by
  have hg := sector_gcd hr hs hc
  have eq := Nat.gcd_mul_left 5 ((4 ^ r + 1) / 5) ((4 ^ s + 1) / 5)
  rw [Nat.mul_div_cancel_left' (five_dvd hr), Nat.mul_div_cancel_left' (five_dvd hs), hg] at eq
  omega

/-- Any divisor greater than one occurs in at most one of two stripped sectors. -/
theorem stripped_disjoint {r s q : Nat} (hr : r % 2 = 1) (hs : s % 2 = 1)
    (hc : Nat.gcd r s = 1) (hq : 1 < q) (hqr : q ∣ (4 ^ r + 1) / 5) :
    ¬ q ∣ (4 ^ s + 1) / 5 := by
  intro hqs
  have h := Nat.dvd_gcd hqr hqs
  rw [stripped_gcd hr hs hc] at h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

end Repeated41SectorGCD
