import TwoDoublingOrbits

namespace W50.FourPaletteFrobenius

theorem cube_sub {F : Type*} [CommRing F] (h3 : (3:F)=0) (x s : F) :
    (x-s)^3=x^3-s^3 := by
  calc
    _ = x^3-s^3+3*(x*s^2-x^2*s) := by ring
    _ = _ := by rw [h3]; simp

def basis18 {F : Type*} [CommRing F] (x y B : F) : Fin 18 → F :=
  ![x^0*y^0,
    x^0*y^1,
    x^0*y^2,
    x^0*y^3,
    x^0*y^4,
    x^1*y^0,
    x^1*y^1,
    x^1*y^3,
    x^1*y^4,
    x^2*y^0,
    x^3*y^0,
    x^3*y^1,
    x^3*y^3,
    x^3*y^4+2*B*x^1*y^2,
    x^4*y^0,
    x^4*y^1,
    x^4*y^3+2*B*x^2*y^1,
    x^4*y^4+B*x^2*y^2]

def coeff18 {F : Type*} [CommRing F] (s t A B C D : F) : Fin 18 → F :=
  ![1*1*(-s)^4*(-t)^4 + (-A)*1*(-s)^3*(-t)^3 + B*1*(-s)^2*(-t)^2 + (-C)*1*(-s)^1*(-t)^1 + D*1*(-s)^0*(-t)^0,
    1*1*(-s)^4*(-t)^3 + B*2*(-s)^2*(-t)^1 + (-C)*1*(-s)^1*(-t)^0,
    B*1*(-s)^2*(-t)^0,
    1*1*(-s)^4*(-t)^1 + (-A)*1*(-s)^3*(-t)^0,
    1*1*(-s)^4*(-t)^0,
    1*1*(-s)^3*(-t)^4 + B*2*(-s)^1*(-t)^2 + (-C)*1*(-s)^0*(-t)^1,
    1*1*(-s)^3*(-t)^3 + B*4*(-s)^1*(-t)^1 + (-C)*1*(-s)^0*(-t)^0,
    1*1*(-s)^3*(-t)^1,
    1*1*(-s)^3*(-t)^0,
    B*1*(-s)^0*(-t)^2,
    1*1*(-s)^1*(-t)^4 + (-A)*1*(-s)^0*(-t)^3,
    1*1*(-s)^1*(-t)^3,
    1*1*(-s)^1*(-t)^1 + (-A)*1*(-s)^0*(-t)^0,
    1*1*(-s)^1*(-t)^0,
    1*1*(-s)^0*(-t)^4,
    1*1*(-s)^0*(-t)^3,
    1*1*(-s)^0*(-t)^1,
    1*1*(-s)^0*(-t)^0]

theorem eval18 {F : Type*} [CommRing F] (h3 : (3:F)=0)
    (x y s t A B C D : F) :
    (∑ j : Fin 18, coeff18 s t A B C D j * basis18 x y B j) =
      ((x-s)*(y-t))^4-A*((x-s)*(y-t))^3+B*((x-s)*(y-t))^2-C*((x-s)*(y-t))+D := by
  have hq : ((x-s)*(y-t))^3=(x^3-s^3)*(y^3-t^3) := by
    rw [mul_pow, cube_sub h3 x s, cube_sub h3 y t]
  calc
    _ = (x^3-s^3)*(y^3-t^3)*((x-s)*(y-t)) -
        A*((x^3-s^3)*(y^3-t^3)) + B*((x-s)*(y-t))^2 -
        C*((x-s)*(y-t))+D := by
      simp [coeff18, basis18, Fin.sum_univ_succ] <;> ring
    _ = _ := by rw [← hq]; ring

def basis16 {F : Type*} [CommRing F] (x y : F) : Fin 16 → F :=
  ![x^0*y^0,
    x^0*y^1,
    x^0*y^3,
    x^0*y^4,
    x^1*y^0,
    x^1*y^1,
    x^1*y^3,
    x^1*y^4,
    x^3*y^0,
    x^3*y^1,
    x^3*y^3,
    x^3*y^4,
    x^4*y^0,
    x^4*y^1,
    x^4*y^3,
    x^4*y^4]

def coeff16 {F : Type*} [CommRing F] (s t A C D : F) : Fin 16 → F :=
  ![1*1*(-s)^4*(-t)^4 + (-A)*1*(-s)^3*(-t)^3 + (-C)*1*(-s)^1*(-t)^1 + D*1*(-s)^0*(-t)^0,
    1*1*(-s)^4*(-t)^3 + (-C)*1*(-s)^1*(-t)^0,
    1*1*(-s)^4*(-t)^1 + (-A)*1*(-s)^3*(-t)^0,
    1*1*(-s)^4*(-t)^0,
    1*1*(-s)^3*(-t)^4 + (-C)*1*(-s)^0*(-t)^1,
    1*1*(-s)^3*(-t)^3 + (-C)*1*(-s)^0*(-t)^0,
    1*1*(-s)^3*(-t)^1,
    1*1*(-s)^3*(-t)^0,
    1*1*(-s)^1*(-t)^4 + (-A)*1*(-s)^0*(-t)^3,
    1*1*(-s)^1*(-t)^3,
    1*1*(-s)^1*(-t)^1 + (-A)*1*(-s)^0*(-t)^0,
    1*1*(-s)^1*(-t)^0,
    1*1*(-s)^0*(-t)^4,
    1*1*(-s)^0*(-t)^3,
    1*1*(-s)^0*(-t)^1,
    1*1*(-s)^0*(-t)^0]

theorem eval16 {F : Type*} [CommRing F] (h3 : (3:F)=0)
    (x y s t A C D : F) :
    (∑ j : Fin 16, coeff16 s t A C D j * basis16 x y j) =
      ((x-s)*(y-t))^4-A*((x-s)*(y-t))^3-C*((x-s)*(y-t))+D := by
  have hq : ((x-s)*(y-t))^3=(x^3-s^3)*(y^3-t^3) := by
    rw [mul_pow, cube_sub h3 x s, cube_sub h3 y t]
  calc
    _ = (x^3-s^3)*(y^3-t^3)*((x-s)*(y-t)) -
        A*((x^3-s^3)*(y^3-t^3)) -
        C*((x-s)*(y-t))+D := by
      simp [coeff16, basis16, Fin.sum_univ_succ] <;> ring
    _ = _ := by rw [← hq]; ring

def e1 {F : Type*} [CommRing F] (a b c d : F) : F := a+b+c+d
def e2 {F : Type*} [CommRing F] (a b c d : F) : F := a*b+a*c+a*d+b*c+b*d+c*d
def e3 {F : Type*} [CommRing F] (a b c d : F) : F := a*b*c+a*b*d+a*c*d+b*c*d
def e4 {F : Type*} [CommRing F] (a b c d : F) : F := a*b*c*d

theorem product_expansion {F : Type*} [CommRing F] (q a b c d : F) :
    q^4-e1 a b c d*q^3+e2 a b c d*q^2-e3 a b c d*q+e4 a b c d =
    (q-a)*(q-b)*(q-c)*(q-d) := by
  unfold e1 e2 e3 e4
  ring

theorem split_bound18 {F : Type*} [Field F] (h3 : (3:F)=0) (n : ℕ)
    (x y : Fin n → F) (a b c d : F)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (h : ∀ i k : Fin n, i≠k →
      (x k-x i)*(y k-y i)=a ∨ (x k-x i)*(y k-y i)=b ∨
      (x k-x i)*(y k-y i)=c ∨ (x k-x i)*(y k-y i)=d) : n ≤ 18 := by
  refine Erdos132.TwoDoublingOrbits.diagonal_evaluation_bound n 18
    (fun i => coeff18 (x i) (y i) (e1 a b c d) (e2 a b c d) (e3 a b c d) (e4 a b c d))
    (fun j k => basis18 (x k) (y k) (e2 a b c d) j)
    (e4 a b c d) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  · intro i k
    rw [eval18 h3, product_expansion]
    by_cases hik : i=k
    · subst k
      simp [e4]
      <;> ring
    · rw [if_neg hik]
      rcases h i k hik with h' | h' | h' | h' <;> rw [h'] <;> ring

theorem split_bound16 {F : Type*} [Field F] (h3 : (3:F)=0) (n : ℕ)
    (x y : Fin n → F) (a b c d : F)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) (hz : e2 a b c d=0)
    (h : ∀ i k : Fin n, i≠k →
      (x k-x i)*(y k-y i)=a ∨ (x k-x i)*(y k-y i)=b ∨
      (x k-x i)*(y k-y i)=c ∨ (x k-x i)*(y k-y i)=d) : n ≤ 16 := by
  refine Erdos132.TwoDoublingOrbits.diagonal_evaluation_bound n 16
    (fun i => coeff16 (x i) (y i) (e1 a b c d) (e3 a b c d) (e4 a b c d))
    (fun j k => basis16 (x k) (y k) j)
    (e4 a b c d) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  · intro i k
    rw [eval16 h3]
    have hp := product_expansion ((x k-x i)*(y k-y i)) a b c d
    rw [hz, zero_mul, add_zero] at hp
    rw [hp]
    by_cases hik : i=k
    · subst k
      simp [e4]
      <;> ring
    · rw [if_neg hik]
      rcases h i k hik with h' | h' | h' | h' <;> rw [h'] <;> ring

end W50.FourPaletteFrobenius

#print axioms W50.FourPaletteFrobenius.cube_sub
#print axioms W50.FourPaletteFrobenius.eval18
#print axioms W50.FourPaletteFrobenius.eval16
#print axioms W50.FourPaletteFrobenius.product_expansion
#print axioms W50.FourPaletteFrobenius.split_bound18
#print axioms W50.FourPaletteFrobenius.split_bound16
