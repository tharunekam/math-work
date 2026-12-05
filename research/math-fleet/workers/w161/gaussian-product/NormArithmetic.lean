import Init

namespace GaussianProduct

private theorem coprime_factor (r a b : Nat) (hr : r ∣ a) (hab : a.Coprime b) : r.Coprime b := by
  have d : r.gcd b ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hr) (Nat.gcd_dvd_right _ _)
  change a.gcd b=1 at hab
  rw [hab] at d
  change r.gcd b=1
  exact Nat.dvd_one.mp d

theorem norm_split {a b r s : Nat} (ha : 0<a) (hb : 0<b) (hc:a.Coprime b)
    (hr:r∣a^2) (hs:s∣b^2) (eq:r*s=a*b) : r=a ∧ s=b := by
  have rb := coprime_factor r (a^2) b hr (hc.pow_left 2)
  have sa := coprime_factor s (b^2) a hs (hc.symm.pow_left 2)
  have rd : r∣a := rb.dvd_of_dvd_mul_right ⟨s,eq.symm⟩
  have sd : s∣b := sa.dvd_of_dvd_mul_left ⟨r,by rw [←eq,Nat.mul_comm]⟩
  have rle := Nat.le_of_dvd ha rd
  have sle := Nat.le_of_dvd hb sd
  have ra : r=a := by
    by_cases h : r=a
    · exact h
    · have rlt : r<a := by omega
      have h₁ := Nat.mul_le_mul_left r sle
      have h₂ := Nat.mul_lt_mul_of_pos_right rlt hb
      omega
  subst r
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha eq⟩

#print axioms norm_split
end GaussianProduct
