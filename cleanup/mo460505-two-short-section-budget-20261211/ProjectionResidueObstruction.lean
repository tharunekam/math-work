import Mathlib

namespace MO460505.ProjectionResidueObstruction

theorem small_cover_impossible (n : ℤ) (h1 : 1 ≤ n) (h4 : n ≤ 4)
    (hc : 13 ≤ 4*(n-1)) : False := by
  omega

theorem five_class_signs (a b t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : a+2*b+3*t=45) (hn : a+b=5) :
    (a=1 ∧ b=4) ∨ (a=4 ∧ b=1) := by
  omega

theorem six_class_signs (a b t : ℤ) (ha : 0 < a) (hb : 0 < b)
    (ht : a+2*b+3*t=45) (hn : a+b=6) : a=3 ∧ b=3 ∧ t=12 := by
  omega

theorem fibre_triples (z d t : ℤ) (hz : 0 ≤ z) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hcount : z+d+t=6) (hmass : 2*d+3*t=15) : 3 ≤ t := by
  omega

theorem slice_parity (x y z : ℤ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h1 : (3*(12-(x+y+z))+9*x)%2=0)
    (h2 : (3*(12-(x+y+z))+9*y)%2=0)
    (h3 : (3*(12-(x+y+z))+9*z)%2=0) :
    x+y+z=0 ∨ x+y+z=3 := by
  have hxa : 0 ≤ x := hx.1
  have hxb : x ≤ 1 := hx.2
  have hya : 0 ≤ y := hy.1
  have hyb : y ≤ 1 := hy.2
  have hza : 0 ≤ z := hz.1
  have hzb : z ≤ 1 := hz.2
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *

theorem affine_pair_contradiction (m p q : ℤ)
    (hm : 3*m=48) (hp : p=3*m) (hq : q=54)
    (hpair : p+q≤66) : False := by
  omega

theorem endpoint_bound (a b t D : ℤ)
    (ht : a+2*b+3*t=45) (hd : D=b+3*t)
    (hgap : 6 ≤ a+b) (hnot : a+b ≠ 6) : D ≤ 38 := by
  omega

end MO460505.ProjectionResidueObstruction

#print axioms MO460505.ProjectionResidueObstruction.small_cover_impossible
#print axioms MO460505.ProjectionResidueObstruction.five_class_signs
#print axioms MO460505.ProjectionResidueObstruction.six_class_signs
#print axioms MO460505.ProjectionResidueObstruction.fibre_triples
#print axioms MO460505.ProjectionResidueObstruction.slice_parity
#print axioms MO460505.ProjectionResidueObstruction.affine_pair_contradiction
#print axioms MO460505.ProjectionResidueObstruction.endpoint_bound
