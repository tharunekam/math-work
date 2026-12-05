import GaussianDyadic
import Mathlib.Tactic.Linarith

namespace Erdos132.QuadraticDyadic

/-- If the second coefficient is 1 modulo 4, a primitive integral displacement
has weighted squared length 1 or 2 modulo 4 according to its two parities. -/
private theorem square_mod_four (z : ℤ) :
    z^2 % 4 = if z%2=0 then 0 else 1 := by
  by_cases e : z%2=0
  · have expression : z^2=4*((z/2)^2) := by
      conv_lhs => rw [show z=2*(z/2) from by omega]
      ring
    simp [expression,e]
  · have expression : z^2=4*((z/2)^2+z/2)+1 := by
      conv_lhs => rw [show z=2*(z/2)+1 from by omega]
      ring
    rw [expression,if_neg e]
    omega

private theorem val_of_odd (z : ℤ) (h : z%2 ≠ 0) : padicValInt 2 z=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  rintro ⟨k,hk⟩
  omega

private theorem val_of_two_mod_four (z : ℤ) (h : z%4=2) : padicValInt 2 z=1 := by
  have eq : z = (z/2)*2 := by omega
  have odd : (z/2)%2 ≠ 0 := by omega
  have nz : z/2≠0 := by omega
  calc padicValInt 2 z = padicValInt 2 ((z/2)*2) := congrArg (padicValInt 2) eq
       _ = padicValInt 2 (z/2)+1 := padicValInt_mul_eq_succ (p:=2) (z/2) nz
       _ = 1 := by rw [val_of_odd _ odd]

private theorem scale_four (z : ℤ) (nz : z ≠ 0) :
    padicValInt 2 (z*2*2)=padicValInt 2 z+2 := by
  have hn : z*2≠0 := mul_ne_zero nz (by decide)
  rw [padicValInt_mul_eq_succ (p:=2) (z*2) hn,padicValInt_mul_eq_succ (p:=2) z nz]

/-- Weighting the vertical squared displacement by an integer congruent to
one modulo four preserves its Gaussian dyadic grade. -/
theorem weighted_grade (c a b : ℤ) (na : a^2+(4*c+1)*b^2≠0) (nb : a^2+b^2≠0) :
    padicValInt 2 (a^2+(4*c+1)*b^2)=padicValInt 2 (a^2+b^2) := by
  by_cases e : a%2=0 ∧ b%2=0
  · obtain ⟨u,hu⟩ : (2 : ℤ) ∣ a := by exact ⟨a/2,by omega⟩
    obtain ⟨v,hv⟩ : (2 : ℤ) ∣ b := by exact ⟨b/2,by omega⟩
    have fa : a^2+(4*c+1)*b^2=(u^2+(4*c+1)*v^2)*2*2 := by rw [hu,hv]; ring
    have fb : a^2+b^2=(u^2+v^2)*2*2 := by rw [hu,hv]; ring
    have nua : u^2+(4*c+1)*v^2≠0 := fun h => na (by simp [fa,h])
    have nub : u^2+v^2≠0 := fun h => nb (by simp [fb,h])
    rw [fa,fb,scale_four _ nua,scale_four _ nub,weighted_grade c u v nua nub]
  · have fa : a^2+(4*c+1)*b^2 = a^2+b^2+4*(c*b^2) := by ring
    have sa := square_mod_four a
    have sb := square_mod_four b
    have mods : (a^2+b^2)%4=1 ∨ (a^2+b^2)%4=2 := by
      split at sa <;> split at sb <;> omega
    rcases mods with m | m
    · rw [val_of_odd _ (by omega),val_of_odd _ (by omega)]
    · rw [val_of_two_mod_four _ (by omega),val_of_two_mod_four _ m]
termination_by a.natAbs+b.natAbs
decreasing_by
  have ha := congrArg Int.natAbs hu
  have hb := congrArg Int.natAbs hv
  simp [Int.natAbs_mul] at ha hb
  have pos : u.natAbs+v.natAbs≠0 := by
    intro h
    have zu : u.natAbs=0 := by omega
    have zv : v.natAbs=0 := by omega
    have zu' : u=0 := Int.natAbs_eq_zero.mp zu
    have zv' : v=0 := Int.natAbs_eq_zero.mp zv
    simp [zu',zv'] at nub
  omega

end Erdos132.QuadraticDyadic

#print axioms Erdos132.QuadraticDyadic.weighted_grade
