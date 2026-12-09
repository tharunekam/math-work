import Mathlib

namespace Erdos132.CycleTurns

/-- Consecutive unit diameter vectors cannot differ by a cube root of unity
when their two-step chord is strictly shorter than the diameter. -/
theorem turn_not_cube {a : ℂ} (unit : ‖a‖=1) (short : ‖1+a‖<1) : a^3≠1 := by
  intro h
  by_cases he : a=1
  · subst a
    norm_num at short
  · have h₀ : (a-1)*(a^2+a+1)=0 := by linear_combination h
    have h₁ := (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr he)
    have h₂ : 1+a = -a^2 := by linear_combination h₁
    rw [h₂,norm_neg,norm_pow,unit] at short
    norm_num at short

/-- The common pair of equal hull chords and the closed walk already exclude
the nonperiodic ABABABCCB ranked diameter paths. d is the product of the
first two turn ratios, and c is the third turn ratio. -/
theorem mixed_turns_impossible {d c : ℂ} (hd : d≠0) (hc : c≠0)
    (hf : (1+d+d^2+d^3)+d^3*c+d^3*(1+d+d^2+d^3)*c^2=0)
    (he : (1+d)*(1+d^9*c^4)+d^3*(1+d+d^2+d^3+d^4)*c^2=0)
    (different : d^4*c^2 ≠ c) (not_cube : (d^4*c^2)^3 ≠ 1) : False := by
  let R := 1+d+d^2+d^3
  let S := 1+d+d^2+d^3+d^4
  let y := d^3*c^2
  let b := 2*R^2-d^3
  let u := (1+d)*d^3*(d^3-2*R^2)+S*R^2
  let v := (1+d)*(1-d^3)*R^2
  have f : R+d^3*c+d^3*R*c^2=0 := hf
  have rne : R≠0 := by
    intro hr
    have z : d^3*c=0 := by simpa [hr] using f
    exact (mul_ne_zero (pow_ne_zero _ hd) hc) z
  have fs : (1+d)*(1+d^2)≠0 := by
    intro hz
    apply rne
    dsimp [R]
    linear_combination hz
  have oneplus : 1+d ≠ 0 := fun h => fs (by rw [h,zero_mul])
  have squareplus : 1+d^2 ≠ 0 := fun h => fs (by rw [h,mul_zero])
  have g : R^2*y^2+b*y+R^2=0 := by
    dsimp [b,y]
    linear_combination (R*(1+d^3*c^2)-d^3*c)*f
  have e : (1+d)*(1+d^3*y^2)+S*y=0 := by
    dsimp [S,y]
    linear_combination he
  have lin : u*y+v=0 := by
    dsimp only [u,v]
    dsimp only [b] at g
    linear_combination R^2*e - (1+d)*d^3*g
  have normeq : R^2*v^2-b*u*v+R^2*u^2=0 := by
    linear_combination u^2*g + (R^2*(v-u*y)-b*u)*lin
  have fact :
      d^3*(1+d)^4*(1+d^2)^2*(1+d+d^2)^3*(1+d^3+d^6)=0 := by
    dsimp [u,v,b,R,S] at normeq
    linear_combination normeq
  have split : 1+d+d^2=0 ∨ 1+d^3+d^6=0 := by
    by_cases h : 1+d+d^2=0
    · exact Or.inl h
    · right
      exact (mul_eq_zero.mp fact).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd)
          (pow_ne_zero _ oneplus)) (pow_ne_zero _ squareplus)) (pow_ne_zero _ h))
  have total : 1+d+d^2+d^3+d^4+d^5+d^6+d^7+d^8=0 := by
    rcases split with h | h
    · linear_combination (1+d^3+d^6)*h
    · linear_combination (1+d+d^2)*h
  have ninth : d^9=1 := by linear_combination (d-1)*total
  have prod : (d^3*R)*((c-d)*(c-d^5))=0 := by
    dsimp [R]
    linear_combination hf - d^3*c*total + (1+d+d^2+d^3)*ninth
  have roots := mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
    (mul_ne_zero (pow_ne_zero _ hd) rne))
  rcases roots with h | h
  · have h' := sub_eq_zero.mp h
    apply not_cube
    rw [h']
    calc
      (d^4*d^2)^3 = (d^9)^2 := by ring
      _ = 1 := by simp only [ninth, one_pow]
  · have h' := sub_eq_zero.mp h
    apply different
    rw [h']
    calc
      d^4*(d^5)^2 = d^5*d^9 := by ring
      _ = d^5 := by rw [ninth,mul_one]

#print axioms turn_not_cube
#print axioms mixed_turns_impossible

end Erdos132.CycleTurns
