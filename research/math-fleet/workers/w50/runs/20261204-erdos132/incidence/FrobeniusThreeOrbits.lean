import TwoDoublingOrbits

namespace Erdos132.FrobeniusThreeOrbits

theorem cube_sub {F : Type*} [CommRing F] (h3 : (3:F)=0) (x s : F) :
    (x-s)^3=x^3-s^3 := by
  calc
    _ = x^3-s^3+3*(x*s^2-x^2*s) := by ring
    _ = _ := by rw [h3]; simp

def basis11 {F : Type*} [CommRing F] (x y a b c : F) : Fin 11 → F :=
  ![x^0 * y^0,
    x^0 * y^1,
    x^0 * y^2,
    x^1 * y^0,
    x^1 * y^1,
    x^1 * y^2,
    x^2 * y^0,
    x^2 * y^1,
    y^3,
    x^3,
    x^3*y^3-(a+b+c)*x^2*y^2]

def coeff11 {F : Type*} [CommRing F] (s t a b c : F) : Fin 11 → F :=
  ![(-(a*b*c)) * 1 * (-s)^0 * (-t)^0 + (a*b+a*c+b*c) * 1 * (-s)^1 * (-t)^1 + (-(a+b+c)) * 1 * (-s)^2 * (-t)^2 + s^3*t^3,
    (a*b+a*c+b*c) * 1 * (-s)^1 * (-t)^0 + (-(a+b+c)) * 2 * (-s)^2 * (-t)^1,
    (-(a+b+c)) * 1 * (-s)^2 * (-t)^0,
    (a*b+a*c+b*c) * 1 * (-s)^0 * (-t)^1 + (-(a+b+c)) * 2 * (-s)^1 * (-t)^2,
    (a*b+a*c+b*c) * 1 * (-s)^0 * (-t)^0 + (-(a+b+c)) * 4 * (-s)^1 * (-t)^1,
    (-(a+b+c)) * 2 * (-s)^1 * (-t)^0,
    (-(a+b+c)) * 1 * (-s)^0 * (-t)^2,
    (-(a+b+c)) * 2 * (-s)^0 * (-t)^1,
    -s^3,
    -t^3,
    1]

theorem eval11 {F : Type*} [CommRing F] (h3 : (3:F)=0)
    (x y s t a b c : F) :
    (∑ j : Fin 11, coeff11 s t a b c j * basis11 x y a b c j) =
      ((x-s)*(y-t)-a)*((x-s)*(y-t)-b)*((x-s)*(y-t)-c) := by
  have hq : ((x-s)*(y-t))^3=(x^3-s^3)*(y^3-t^3) := by
    rw [mul_pow, cube_sub h3 x s, cube_sub h3 y t]
  calc
    _ = (x^3-s^3)*(y^3-t^3) - (a+b+c)*((x-s)*(y-t))^2 +
          (a*b+a*c+b*c)*((x-s)*(y-t))-a*b*c := by
      simp [coeff11, basis11, Fin.sum_univ_succ] <;> ring
    _ = _ := by rw [← hq]; ring

def basis6 {F : Type*} [CommRing F] (x y a b c : F) : Fin 6 → F :=
  ![1,x,y,x^3,y^3,x^3*y^3+(a*b+a*c+b*c)*x*y]

def coeff6 {F : Type*} [CommRing F] (s t a b c : F) : Fin 6 → F :=
  ![s^3*t^3+(a*b+a*c+b*c)*s*t-a*b*c,
    -(a*b+a*c+b*c)*t,-(a*b+a*c+b*c)*s,-t^3,-s^3,1]

theorem eval6 {F : Type*} [CommRing F] (h3 : (3:F)=0)
    (x y s t a b c : F) (hsum : a+b+c=0) :
    (∑ j : Fin 6, coeff6 s t a b c j * basis6 x y a b c j) =
      ((x-s)*(y-t)-a)*((x-s)*(y-t)-b)*((x-s)*(y-t)-c) := by
  have hq : ((x-s)*(y-t))^3=(x^3-s^3)*(y^3-t^3) := by
    rw [mul_pow, cube_sub h3 x s, cube_sub h3 y t]
  calc
    _ = (x^3-s^3)*(y^3-t^3) +
          (a*b+a*c+b*c)*((x-s)*(y-t))-a*b*c := by
      simp [coeff6, basis6, Fin.sum_univ_succ] <;> ring
    _ = ((x-s)*(y-t))^3 - (a+b+c)*((x-s)*(y-t))^2 +
          (a*b+a*c+b*c)*((x-s)*(y-t))-a*b*c := by
      rw [← hq, hsum]; ring
    _ = _ := by ring

theorem split_bound11 {F : Type*} [Field F] (h3 : (3:F)=0) (n : ℕ)
    (x y : Fin n → F) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∀ i k : Fin n, i ≠ k →
      (x k-x i)*(y k-y i)=a ∨
      (x k-x i)*(y k-y i)=b ∨
      (x k-x i)*(y k-y i)=c) : n ≤ 11 := by
  refine Erdos132.TwoDoublingOrbits.diagonal_evaluation_bound n 11
    (fun i => coeff11 (x i) (y i) a b c)
    (fun j k => basis11 (x k) (y k) a b c j)
    ((-a)*(-b)*(-c)) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb))
      (neg_ne_zero.mpr hc)
  · intro i k
    rw [eval11 h3]
    by_cases hik : i=k
    · subst k
      simp
    · rw [if_neg hik]
      rcases h i k hik with h' | h' | h' <;> rw [h'] <;> ring

theorem split_bound6 {F : Type*} [Field F] (h3 : (3:F)=0) (n : ℕ)
    (x y : Fin n → F) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a+b+c=0)
    (h : ∀ i k : Fin n, i ≠ k →
      (x k-x i)*(y k-y i)=a ∨
      (x k-x i)*(y k-y i)=b ∨
      (x k-x i)*(y k-y i)=c) : n ≤ 6 := by
  refine Erdos132.TwoDoublingOrbits.diagonal_evaluation_bound n 6
    (fun i => coeff6 (x i) (y i) a b c)
    (fun j k => basis6 (x k) (y k) a b c j)
    ((-a)*(-b)*(-c)) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb))
      (neg_ne_zero.mpr hc)
  · intro i k
    rw [eval6 h3 _ _ _ _ _ _ _ hsum]
    by_cases hik : i=k
    · subst k
      simp
    · rw [if_neg hik]
      rcases h i k hik with h' | h' | h' <;> rw [h'] <;> ring

theorem saturation_square {F : Type*} [Field F] (c e z : F)
    (hc : c ≠ 0) (he : e ≠ 0) (h : c^11=z^2*e^7) :
    ∃ t : F, c/e=t^2 := by
  refine ⟨z*e^3/c^5, ?_⟩
  field_simp [hc, he] <;> linear_combination h

end Erdos132.FrobeniusThreeOrbits

#print axioms Erdos132.FrobeniusThreeOrbits.cube_sub
#print axioms Erdos132.FrobeniusThreeOrbits.eval11
#print axioms Erdos132.FrobeniusThreeOrbits.eval6
#print axioms Erdos132.FrobeniusThreeOrbits.split_bound11
#print axioms Erdos132.FrobeniusThreeOrbits.split_bound6
#print axioms Erdos132.FrobeniusThreeOrbits.saturation_square
