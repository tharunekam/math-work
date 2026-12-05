prelude
import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.Fin.Lemmas
import Init.TacticsExtra
import Init.ByCases
import Init.RCases
import Init.Omega

namespace A154258.ThirdFactor

/-- The only ordered pairs of orbit sizes compatible with both single-prime
exclusions and the simultaneous two-fiber bound. -/
def Allowed (d e : Nat) : Prop :=
  (d = 1 ∧ e = 1) ∨ (d = 1 ∧ e = 2) ∨ (d = 2 ∧ e = 2) ∨
  (d = 2 ∧ e = 4) ∨ (d = 3 ∧ e = 3) ∨ (d = 3 ∧ e = 6) ∨ (d = 4 ∧ e = 4)

/-- Write the two sizes as g*a and g*b, where g is their gcd. After cancelling
g in the union bound, g*a*b ≤ 2*(a+b). Each reduced orbit has size at most
two because the other exceptional prime can first be avoided. -/
theorem allowed_of_reduced (g a b : Nat) (hg : 0 < g) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 2) (hc : g * a * b ≤ 2 * (a + b)) :
    Allowed (g * a) (g * b) := by
  have h₁ : a = 1 ∨ a = 2 := by omega
  have h₂ : b = 1 ∨ b = 2 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    simp only [Allowed, Nat.mul_one] at * <;> omega

/-- The common multiplier 12 is sufficient to preserve both exceptional
periods once each period divides its ordinary stride times its orbit size. -/
theorem periods_dvd_twelve (L p q d e : Nat) (h : Allowed d e)
    (hp : p ∣ L * d) (hq : q ∣ L * e) : p ∣ L * 12 ∧ q ∣ L * 12 := by
  have hd : d ∣ 12 ∧ e ∣ 12 := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  exact ⟨Nat.dvd_trans hp (Nat.mul_dvd_mul_left L hd.1),
    Nat.dvd_trans hq (Nat.mul_dvd_mul_left L hd.2)⟩

end A154258.ThirdFactor

#print axioms A154258.ThirdFactor.allowed_of_reduced
#print axioms A154258.ThirdFactor.periods_dvd_twelve
