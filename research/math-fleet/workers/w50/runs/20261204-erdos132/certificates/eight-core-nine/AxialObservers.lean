import Mathlib

namespace Erdos132.AxialObservers

/-- A common sum over a pinned list of squared distances confines the signed
line parameter to a single quadratic equation. Three distinct line
parameters cannot have the same sum. -/
theorem at_most_two {a b c d t u v : ℝ} (ha : a ≠ 0)
    (ht : a*t^2+b*t+c=d) (hu : a*u^2+b*u+c=d)
    (hv : a*v^2+b*v+c=d) (htu : t ≠ u) (htv : t ≠ v) : u=v := by
  have pu : (t-u)*(a*(t+u)+b)=0 := by linear_combination ht-hu
  have pv : (t-v)*(a*(t+v)+b)=0 := by linear_combination ht-hv
  have eu := (mul_eq_zero.mp pu).resolve_left (sub_ne_zero.mpr htu)
  have ev := (mul_eq_zero.mp pv).resolve_left (sub_ne_zero.mpr htv)
  have result : a*(u-v)=0 := by linear_combination eu-ev
  exact sub_eq_zero.mp ((mul_eq_zero.mp result).resolve_left ha)

/-- In Euclidean coordinates an observer moving along a fixed line sees
exactly this quadratic polynomial when its squared spokes are added. -/
theorem line_sum {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (t : ℝ) :
    (∑ i ∈ S, ((t-x i)^2+(y i)^2)) =
      (S.card : ℝ)*t^2 - 2*t*(∑ i ∈ S, x i) +
      ∑ i ∈ S, ((x i)^2+(y i)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- The four spokes from one square come in two opposing pairs. -/
theorem four_spoke_moment (s u v : ℝ) :
    4*((s+u)^2+(s-u)^2+(s+v)^2+(s-v)^2) -
      ((s+u)+(s-u)+(s+v)+(s-v))^2 = 8*(u^2+v^2) := by ring

/-- Eliminate the unknown squared observer radius r using the mean and variance. -/
theorem fourth_spoke_equation {U Q d R r : ℝ}
    (hmean : U+d=4*(R+r))
    (hvar : 4*(Q+d^2)-(U+d)^2=32*R*r) :
    4*(Q+d^2)-(U+d)^2=8*R*(U+d)-32*R^2 := by
  linear_combination hvar - 8*R*hmean

theorem at_most_two_fourth_spokes {U Q R t u v : ℝ}
    (ht : 4*(Q+t^2)-(U+t)^2=8*R*(U+t)-32*R^2)
    (hu : 4*(Q+u^2)-(U+u)^2=8*R*(U+u)-32*R^2)
    (hv : 4*(Q+v^2)-(U+v)^2=8*R*(U+v)-32*R^2)
    (htu : t ≠ u) (htv : t ≠ v) : u = v := by
  have root (x : ℝ) (hx : 4*(Q+x^2)-(U+x)^2=8*R*(U+x)-32*R^2) :
      3*x^2+(-2*U-8*R)*x+(4*Q-U^2-8*R*U+32*R^2)=0 := by
    linear_combination hx
  exact at_most_two (by norm_num : (3:ℝ) ≠ 0) (root t ht) (root u hu) (root v hv) htu htv

#print axioms four_spoke_moment
#print axioms fourth_spoke_equation
#print axioms at_most_two_fourth_spokes
#print axioms at_most_two
#print axioms line_sum

end Erdos132.AxialObservers
