import Init

namespace MathFleet.W104.RationalBlocks

private theorem cancel_coprime_factor {a b z : Nat} (hc : Nat.gcd a b = 1)
    (hz : a ∣ b * z) : a ∣ z := by
  have h := (Nat.dvd_gcd_mul_iff_dvd_mul (k := a) (n := b) (m := z)).mpr hz
  simpa [hc] using h

/-- A divisor of a coprime product that contains half a positive combination
of both factors must be the entire product. -/
theorem full_block {a b t p q : Nat} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.gcd a b = 1)
    (hd : t ∣ a * b) (he : 2*t = p*a + q*b) : t = a*b := by
  obtain ⟨r, hr⟩ := hd
  have hab : 0 < a*b := Nat.mul_pos ha hb
  have hrp : 0 < r := by
    cases r with
    | zero => simp_all
    | succ => omega
  have he' : a*(r*p) + b*(r*q) = (a*b)*2 := by
    calc
      a*(r*p) + b*(r*q) = (p*a+q*b)*r := by rw [Nat.add_mul]; ac_rfl
      _ = (a*b)*2 := by rw [← he, hr]; ac_rfl
  have hdA : a ∣ a*(r*p) + b*(r*q) := by
    rw [he', Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hdB : b ∣ a*(r*p) + b*(r*q) := by
    rw [he', Nat.mul_comm a b, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  obtain ⟨k, hk⟩ := cancel_coprime_factor (a := b) (b := a)
    (by simpa [Nat.gcd_comm] using hc)
    ((Nat.dvd_add_iff_left (Nat.dvd_mul_right b (r*q))).mpr hdB)
  obtain ⟨l, hl⟩ := cancel_coprime_factor hc
    ((Nat.dvd_add_iff_right (Nat.dvd_mul_right a (r*p))).mpr hdA)
  have hsum : k+l=2 := by
    apply Nat.mul_left_cancel hab
    rw [Nat.mul_add]
    calc
      a*b*k + a*b*l = a*(r*p) + b*(r*q) := by rw [hk,hl]; ac_rfl
      _ = _ := he'
  have hkp := Nat.mul_pos hrp hp
  have hlp := Nat.mul_pos hrp hq
  have hk0 : k ≠ 0 := by intro hk0; simp [hk0] at hk; omega
  have hl0 : l ≠ 0 := by intro hl0; simp [hl0] at hl; omega
  have hk1 : k=1 := by omega
  have hl1 : l=1 := by omega
  have hb' : b = r*p := by simpa [hk1] using hk.symm
  have ha' : a = r*q := by simpa [hl1] using hl.symm
  have hg : r ∣ Nat.gcd a b := Nat.dvd_gcd ⟨q,ha'⟩ ⟨p,hb'⟩
  have hr1 : r = 1 := Nat.eq_one_of_dvd_one (hc ▸ hg)
  simpa [hr1] using hr.symm

/-- The central inertia orbit has size (a+b)/2. Any block containing it also
contains whole exterior cycles of lengths a and b. -/
theorem central_block {a b h t i j : Nat} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.gcd a b = 1) (hh : 2*h=a+b)
    (hd : t ∣ a*b) (ht : t=h+i*a+j*b) : t=a*b := by
  apply full_block (p := 2*i+1) (q := 2*j+1) ha hb (by omega) (by omega) hc hd
  rw [ht, Nat.mul_add, Nat.mul_add, hh, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
  rw [← Nat.mul_assoc 2 i a, ← Nat.mul_assoc 2 j b]
  omega

#print axioms full_block
#print axioms central_block

end MathFleet.W104.RationalBlocks
