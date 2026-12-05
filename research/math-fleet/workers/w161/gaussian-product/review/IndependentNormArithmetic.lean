import Init

namespace GaussianProduct

theorem determine_norms {a b x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (hab : a.gcd b = 1) (hxa : x ∣ a * a) (hyb : y ∣ b * b)
    (hprod : x * y = a * b) : x = a ∧ y = b := by
  have hxprod : x ∣ a * b := ⟨y, hprod.symm⟩
  have hyprod : y ∣ b * a := ⟨x, by simpa only [Nat.mul_comm] using hprod.symm⟩
  have hba : b.gcd a = 1 := by rwa [Nat.gcd_comm]
  have dx : x ∣ a := by
    simpa only [Nat.gcd_mul_left, hab, Nat.mul_one] using Nat.dvd_gcd hxa hxprod
  have dy : y ∣ b := by
    simpa only [Nat.gcd_mul_left, hba, Nat.mul_one] using Nat.dvd_gcd hyb hyprod
  have xb := Nat.le_of_dvd ha dx
  have yb := Nat.le_of_dvd hb dy
  have xa : x = a := by
    by_cases hlt : x < a
    · have h1 := Nat.mul_le_mul_left x yb
      have h2 := Nat.mul_lt_mul_of_pos_right hlt hb
      omega
    · omega
  refine ⟨xa, Nat.eq_of_mul_eq_mul_left ha ?_⟩
  simpa only [xa] using hprod

#print axioms determine_norms
end GaussianProduct
