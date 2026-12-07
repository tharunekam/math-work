import Mathlib.Tactic

namespace Erdos132.AmbientFieldRankCharge

/-- Clearing both the field-insertion charge and the ambient pair budget.
The two terms depending on s retain the saving for all forced sites. -/
theorem arithmetic {h s t n q D E d b M T R : ℕ}
    (base : 2 ≤ h) (sites : n=h+s+t) (pred : n=q+1)
    (rank : d+b ≤ 2*s) (reflection : 2*M≤h)
    (labels : D+s*h+T ≤ E+b*M)
    (charge : 2*q*E+t*(t+1) ≤ 2*q*(D+R)+2*s+2*t*n) :
    h*(h-1)+q*h*d+s*(s+2*h-3)+2*q*T ≤ n*q+2*q*R := by
  have rank_h := Nat.mul_le_mul_right h rank
  have reflection_b := Nat.mul_le_mul_left b reflection
  have growth : 2*D+h*d+2*T ≤ 2*E := by
    nlinarith only [rank_h,reflection_b,labels]
  have paid := Nat.mul_le_mul_left q growth
  obtain ⟨H,eq⟩ : ∃ H : ℕ, h=H+2 := ⟨h-2, by omega⟩
  subst h
  have qe : q=H+1+s+t := by omega
  subst q
  subst n
  have h1 : H+2-1=H+1 := by omega
  have h3 : s+2*(H+2)-3=s+2*H+1 := by omega
  rw [h1,h3]
  nlinarith only [paid,charge]

end Erdos132.AmbientFieldRankCharge
#print axioms Erdos132.AmbientFieldRankCharge.arithmetic
