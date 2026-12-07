import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.CirclePaletteMoment

/-- Exact rational lower bound D ≥ s*m²/(2*m+4*J), stated without division.
Typical applications take J=(s−1)I. -/
theorem undiscretized (m D s J a : ℕ) (mass : s*m≤2*a)
    (moment : a^2≤D*(a+s*J)) : s*m^2≤D*(2*m+4*J) := by
  by_cases hz : s=0
  · simp [hz]
  by_cases few : s*m≤2*D
  · calc
      s*m^2 = (s*m)*m := by ring
      _ ≤ (2*D)*m := Nat.mul_le_mul_right _ few
      _ = D*(2*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have beyond : 2*D≤s*m := by omega
  have zlo : (2:ℤ)*D≤(s:ℤ)*m := by exact_mod_cast beyond
  have zma : (s:ℤ)*m≤2*(a:ℤ) := by exact_mod_cast mass
  have zmo : (a:ℤ)^2≤(D:ℤ)*(a+(s:ℤ)*J) := by exact_mod_cast moment
  have az : (0:ℤ)≤a := Nat.cast_nonneg _
  have cross := mul_nonneg (sub_nonneg.mpr zma)
    (show (0:ℤ)≤2*(a:ℤ)+(s:ℤ)*m-2*D by linarith only [zlo,az])
  have product : (s:ℤ)*((s:ℤ)*m^2)≤(s:ℤ)*((D:ℤ)*(2*m+4*(J:ℤ))) := by
    nlinarith only [cross,zmo]
  have nat : s*(s*m^2)≤s*(D*(2*m+4*J)) := by exact_mod_cast product
  exact Nat.le_of_mul_le_mul_left nat (Nat.pos_of_ne_zero hz)

/-- Interpolated moment estimate. There is no lower bound on m or D. -/
theorem density_alternative (m D s I a k : ℕ)
    (mass : s*m≤2*a) (moment : a^2≤D*(a+s^2*I)) :
    s*m≤2*(k+1)*D ∨ k*m^2≤4*(k+1)*D*I := by
  by_cases small : s*m≤2*(k+1)*D
  · exact Or.inl small
  right
  have sp : 0<s := by
    by_contra! z
    have : s=0 := by omega
    simp [this] at small
  have big : (k+1)*D≤a := by
    rw [Nat.mul_assoc] at small
    omega
  have h1 := Nat.mul_le_mul_right a big
  have h2 := Nat.mul_le_mul_left (k+1) moment
  have reduced : k*a^2≤(k+1)*D*s^2*I := by nlinarith only [h1,h2]
  have h3 := Nat.mul_le_mul_left k (Nat.pow_le_pow_left mass 2)
  apply Nat.le_of_mul_le_mul_left (c:=s^2) _ (by positivity)
  nlinarith only [h3,reduced]

/-- The geometric overlap estimate with exact integer coefficients. -/
theorem mixed_moment (m D d s I a k : ℕ) (mass : s*m≤2*a)
    (moment : a^2≤D*(a+s^2*I)) (overlap : I^3*m^2≤220^3*d^4) :
    s*m≤2*(k+1)*D ∨ k^3*m^8≤(880*(k+1))^3*D^3*d^4 := by
  rcases density_alternative m D s I a k mass moment with few|large
  · exact Or.inl few
  right
  calc
    k^3*m^8 = (k*m^2)^3*m^2 := by ring
    _ ≤ (4*(k+1)*D*I)^3*m^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large 3)
    _ = (4*(k+1)*D)^3*(I^3*m^2) := by ring
    _ ≤ (4*(k+1)*D)^3*(220^3*d^4) := Nat.mul_le_mul_left _ overlap
    _ = _ := by ring

/-- The two alternatives calibrated for the internal chord count and
for uniform global counting, respectively. -/
theorem calibrated (m D d s I a : ℕ) (internal : d≤D) (mass : s*m≤2*a)
    (moment : a^2≤D*(a+s^2*I)) (overlap : I^3*m^2≤220^3*d^4) :
    (s*m≤4*D ∨ m^8≤1760^3*D^3*d^4) ∧ (s*m≤20*D ∨ m^8≤(20*D)^7) := by
  constructor
  · simpa only [Nat.reduceAdd,Nat.reduceMul,one_pow,one_mul] using mixed_moment m D d s I a 1 mass moment overlap
  rcases mixed_moment m D d s I a 9 mass moment overlap with few|large
  · exact Or.inl few
  right
  apply Nat.le_of_mul_le_mul_left (c:=9^3) _ (by decide)
  calc
    9^3*m^8 ≤ (880*(9+1))^3*D^3*d^4 := large
    _ ≤ (880*(9+1))^3*D^3*D^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left internal 4)
    _ = (880*(9+1))^3*D^7 := by ring
    _ ≤ (9^3*20^7)*D^7 := Nat.mul_le_mul_right _ (by norm_num)
    _ = 9^3*(20*D)^7 := by ring

end Erdos132.CirclePaletteMoment
#print axioms Erdos132.CirclePaletteMoment.undiscretized
#print axioms Erdos132.CirclePaletteMoment.density_alternative
#print axioms Erdos132.CirclePaletteMoment.mixed_moment
#print axioms Erdos132.CirclePaletteMoment.calibrated
