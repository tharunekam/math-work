import Mathlib.Tactic

namespace Erdos132.RelativeAmbientLoss

/-- Clear denominators in the ambient edge count. There are at most
2 old edges at birth per new label and at most s subsequent old-valued
edges across all retained steps. -/
theorem popular_cap {h s t n P : ℕ} (base : 2 ≤ h) (points : n=h+s+t)
    (charge : 2*(n+1)*P+t*(t+1) ≤ 4*P+2*s+2*t*n) : P ≤ t := by
  by_contra! many
  have ng : 2≤n := by omega
  have bigNat : t+1 ≤ P := by omega
  have big : (t:ℤ)+1 ≤ P := by exact_mod_cast bigNat
  have sizeN : (2:ℤ) ≤ n := by exact_mod_cast ng
  have factor : (0:ℤ) ≤ ((P:ℤ)-t-1)*((n:ℤ)-1) := mul_nonneg (by omega) (by omega)
  have edge : 2*((n:ℤ)+1)*P+t*(t+1) ≤ 4*P+2*s+2*t*n := by exact_mod_cast charge
  have count : (n:ℤ)=h+s+t := by exact_mod_cast points
  have size : (2:ℤ)≤h := by exact_mod_cast base
  have positive : (0:ℤ) ≤ (t:ℤ)*((t:ℤ)+1) := by positivity
  nlinarith only [edge,count,size,factor,positive]

/-- The stronger exact inequality keeps the quadratic saving from the
t newly inserted ambient sites. -/
theorem charged_increment {h s t n Dnew R P : ℕ} (base : 2 ≤ h) (points : n=h+s+t)
    (charge : 2*(n+1)*P+t*(t+1) ≤ 4*P+2*s+2*t*n)
    (split : Dnew ≤ R+P) : Dnew ≤ R+t :=
  split.trans (Nat.add_le_add_left (popular_cap base points charge) _)

end Erdos132.RelativeAmbientLoss
#print axioms Erdos132.RelativeAmbientLoss.popular_cap
#print axioms Erdos132.RelativeAmbientLoss.charged_increment
