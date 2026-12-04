import Std

namespace CubeGridResearch

private theorem double_dvd (k x y z : Nat)
    (h₁ : k ∣ x+y) (h₂ : k ∣ y+z) (h₃ : k ∣ z+x) : k ∣ 2*x := by
  have h := Nat.dvd_sub (Nat.dvd_add h₁ h₃) h₂
  have eq : (x+y+(z+x))-(y+z) = 2*x := by omega
  simpa [eq] using h

/-- With no primitivity requirement, the content of the three pair sums
    divides two times the cube of the content of the original row. -/
theorem row_pair_content (a b c k : Nat)
    (hab : k ∣ a^3+b^3) (hbc : k ∣ b^3+c^3) (hca : k ∣ c^3+a^3) :
    k ∣ 2 * (Nat.gcd (Nat.gcd a b) c)^3 := by
  have ha := double_dvd k (a^3) (b^3) (c^3) hab hbc hca
  have hb := double_dvd k (b^3) (c^3) (a^3) hbc hca hab
  have hc := double_dvd k (c^3) (a^3) (b^3) hca hab hbc
  have h := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
  simpa only [Nat.gcd_mul_left, Nat.pow_gcd_pow] using h

theorem primitive_row_pair_content (a b c k : Nat)
    (primitive : Nat.gcd (Nat.gcd a b) c = 1)
    (hab : k ∣ a^3+b^3) (hbc : k ∣ b^3+c^3) (hca : k ∣ c^3+a^3) :
    k ∣ 2 := by
  simpa [primitive] using row_pair_content a b c k hab hbc hca

theorem primitive_row_excludes_common_five (a b c : Nat)
    (primitive : Nat.gcd (Nat.gcd a b) c = 1) :
    ¬ (5 ∣ a^3+b^3 ∧ 5 ∣ b^3+c^3 ∧ 5 ∣ c^3+a^3) := by
  rintro ⟨h₁,h₂,h₃⟩
  exact (by decide : ¬ 5 ∣ 2) (primitive_row_pair_content a b c 5 primitive h₁ h₂ h₃)

#print axioms row_pair_content
#print axioms primitive_row_pair_content
#print axioms primitive_row_excludes_common_five

end CubeGridResearch
