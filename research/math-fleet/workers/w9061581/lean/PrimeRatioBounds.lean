import Mathlib

namespace A226014

theorem odd_geometric_factor (a k : ℕ) :
    ∃ h, (2*a+1)^(2*k+1) = (2*a)*(2*h+1)+1 := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨(2*a+1)^2*h + 2*a^2+3*a+1, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, hh]
    ring

theorem two_power_odd_exponent (p e x : ℕ) (hp : Odd p) (he : Odd e)
    (hd : 2^x ∣ p^e-1) : 2^x ∣ p-1 := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨k, hk⟩ := he
  obtain ⟨h, hh⟩ := odd_geometric_factor a k
  have hprod : p^e-1 = (p-1)*(2*h+1) := by
    rw [show p=2*a+1 by omega, show e=2*k+1 by omega, hh]
    simp
  rw [hprod] at hd
  have hco : (2^x).Coprime (2*h+1) :=
    (Nat.coprime_two_left.mpr (show Odd (2*h+1) from ⟨h, by omega⟩)).pow_left x
  exact hco.dvd_of_dvd_mul_right hd

theorem two_power_even_exponent_bound (p e x : ℕ) (hp : 1 < p) (ho : Odd p)
    (he : Even e) (hne : e ≠ 0) (hd : 2^x ∣ p^e-1) : 2^x ≤ (p+1)*e := by
  have hodd : ¬2 ∣ p := by obtain ⟨k,hk⟩ := ho; omega
  have hbig := one_lt_pow₀ hp hne
  have hx := (padicValNat_dvd_iff_le (by omega)).mp hd
  have hval := padicValNat.pow_two_sub_one hp hodd hne he
  have cases : padicValNat 2 (p+1) ≤ 1 ∨ padicValNat 2 (p-1) ≤ 1 := by
    by_contra no
    push_neg at no
    have ha : 4 ∣ p+1 := (padicValNat_dvd_iff_le
      (by omega)).mpr (show 2 ≤ padicValNat 2 (p+1) by omega)
    have hb : 4 ∣ p-1 := (padicValNat_dvd_iff_le
      (by omega)).mpr (show 2 ≤ padicValNat 2 (p-1) by omega)
    omega
  have cap (a : ℕ) (ha : 0 < a) : 2^(padicValNat 2 a) ≤ a := Nat.le_of_dvd ha
    ((padicValNat_dvd_iff_le ha.ne').mpr le_rfl)
  have bound (a : ℕ) (ha : 0 < a) (h : x ≤ padicValNat 2 a + padicValNat 2 e) :
      2^x ≤ a*e := by
    calc
      2^x ≤ 2^(padicValNat 2 a + padicValNat 2 e) := Nat.pow_le_pow_right (by decide) h
      _ = _ := pow_add _ _ _
      _ ≤ a*e := Nat.mul_le_mul (cap a ha) (cap e (by omega))
  rcases cases with ha|hb
  · exact le_trans (bound (p-1) (by omega) (by omega)) (Nat.mul_le_mul_right e (by omega))
  · exact bound (p+1) (by omega) (by omega)

theorem power_dominates_even_exponent (p k : ℕ) (hp : 7 ≤ p) :
    (2*k+5)*(p+1) < p^(k+2) := by
  induction k with
  | zero =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
    simp only [Nat.mul_zero, Nat.zero_add]
    nlinarith [Nat.zero_le (a^2)]
  | succ k ih =>
    have hstep : (2*(k+1)+5)*(p+1) < 2*((2*k+5)*(p+1)) := by
      nlinarith [Nat.zero_le (k*p)]
    calc
      _ < _ := hstep
      _ < 2*p^(k+2) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ p*p^(k+2) := Nat.mul_le_mul_right _ (by omega)
      _ = p^(k+1+2) := by simpa only [show k+1+2=(k+2)+1 by omega] using (pow_succ' p (k+2)).symm

end A226014

#print axioms A226014.two_power_odd_exponent
#print axioms A226014.two_power_even_exponent_bound
#print axioms A226014.power_dominates_even_exponent
