import RegularHullParameters

namespace Erdos132.RegularHullComparison
open Real

/-- The strict comparison excluding a third-distance neighbor in the inner
region from any singly covered site of an even regular hull. It compares a
measured outer-corner distance with the largest possible junction distance. -/
theorem single_outer_farther {θ v a R r : ℝ} (θpos : 0≤θ) (θcap : θ≤pi/2)
    (vpos : 0≤v) (vcap : v≤θ) (a_eq : a=cos θ)
    (rpos : 0≤r) (small : r≤R) (Rless : R<a) (unit : R<1)
    (certificate : 0 < 1-R^2+2*R*((2*a^2-1)-a*R)) :
    R^2+r^2+2*R*r*cos v < 1+r^2+2*r*cos (θ+v) := by
  have Rpos : 0≤R := rpos.trans small
  have hp := Real.pi_pos
  have cosv := Real.cos_le_cos_of_nonneg_of_le_pi vpos
    (show θ≤pi by linarith only [θcap,hp]) vcap
  have sinv := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(pi/2)≤v by linarith only [vpos,hp]) θcap vcap
  have sinθ : 0≤sin θ := Real.sin_nonneg_of_nonneg_of_le_pi θpos
    (by linarith only [θcap,hp])
  have h1 := mul_le_mul_of_nonneg_left cosv (sub_nonneg.mpr Rless.le)
  have h2 := mul_le_mul_of_nonneg_left sinv sinθ
  have circle := Real.sin_sq_add_cos_sq θ
  rw [←a_eq] at circle h1
  let z := (a-R)*cos v-sin θ*sin v
  have hz : (2*a^2-1)-a*R ≤ z := by
    dsimp only [z]
    nlinarith only [circle,h1,h2]
  have U : 0 < 1-R^2 := by
    have hh := mul_pos (sub_pos.mpr unit) (show 0<1+R by linarith only [Rpos])
    nlinarith only [hh]
  have g : 0 < 1-R^2+2*r*z := by
    by_cases H : 0≤z
    · have p := mul_nonneg rpos H
      linarith only [U,p]
    · have p := mul_le_mul_of_nonpos_right small (le_of_lt (lt_of_not_ge H))
      have q := mul_le_mul_of_nonneg_left hz Rpos
      linarith only [certificate,p,q]
  dsimp only [z] at g
  rw [Real.cos_add,←a_eq]
  nlinarith only [g]

/-- The square gap between the first non-diameter spoke of a double contact
and the largest hull-scaled inner chord in the odd case is a positive cube
factor, valid on the entire physical interval. -/
theorem odd_junction_gap {R a b D d : ℝ}
    (radial : R^2+2*a*R+1=d^2) (second : d^2=2+2*b)
    (hdiam : D^2=2+2*a) :
    (1+R^2+2*R*b)-(D*R)^2=(1-R)^2*(1+R) := by
  linear_combination -R*radial - R*second - R^2*hdiam

/-- The two counting cuts used for regular polygons after separating their
three largest angular levels. -/
theorem no_single_odd {h j u pairs : Nat} (cover : u<j) (rays : j≤h)
    (edges : pairs≤j+2*u) : pairs<h+j+u := by omega

theorem no_single_even {h j u pairs : Nat} (half : 2*j≤h) (defect : u<j)
    (edges : pairs≤2*j+2*u) : pairs<h+j+u := by omega

#print axioms single_outer_farther
#print axioms odd_junction_gap
#print axioms no_single_odd
#print axioms no_single_even
end Erdos132.RegularHullComparison
