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

#print axioms at_most_two
#print axioms line_sum

end Erdos132.AxialObservers
