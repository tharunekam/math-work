import Std

namespace ShortPlanePencils

/-- Zero-weight vertices adjacent to both marked vertices lie in their one common block. -/
theorem pair_weight_bound (w z : Int)
    (many_zero : w + 2 ≤ z) (covered : z ≤ 218 - 9*w) : w ≤ 21 := by omega

/-- A three-point subset has the sum of its pair weights counted twice. -/
theorem three_weight_bound (x y z : Nat)
    (hxy : x+y ≤ 21) (hxz : x+z ≤ 21) (hyz : y+z ≤ 21) : x+y+z ≤ 31 := by omega

theorem exceptional_at_most (w d missed extras : Nat)
    (weight : w+d=36) (packing : extras≤3)
    (incidence : 4+3*w+missed=109+extras) : missed≤3*d := by omega

/-- Summing the exact marginal identity over its three levels. -/
theorem common_difference (a b c A B C F : Int) (total : a+b+c=F)
    (three : A+B+C=3) (ab : 3*(a-b)=A-B) (bc : 3*(b-c)=B-C) :
    3*a-A=F-1 ∧ 3*b-B=F-1 ∧ 3*c-C=F-1 := by omega

theorem positive_fibres_at_thirty_three (directions : Nat)
    (capacity : 9*75 ≤ 27*directions+16*9) : 20 ≤ directions := by omega

theorem nine_planes_second_moment (r3 r6 r9 same : Nat)
    (points : r3+2*r6+3*r9=39)
    (pairs : 3*r3+15*r6+36*r9=144+9*same) : r6+3*r9=3+same := by omega

theorem nine_planes_capacity (r6 r9 same weight : Nat)
    (types : r6+3*r9=3+same)
    (small : same≤2 ∨ (same=3 ∧ 1≤r9))
    (capacity : weight≤48+5*r6+6*r9) : weight<75 := by omega

theorem threefold_fibre_bound (w : Nat) (capacity : 9*w≤27+3*3) : w≤4 := by omega

end ShortPlanePencils

#print axioms ShortPlanePencils.pair_weight_bound
#print axioms ShortPlanePencils.three_weight_bound
#print axioms ShortPlanePencils.exceptional_at_most
#print axioms ShortPlanePencils.common_difference
#print axioms ShortPlanePencils.positive_fibres_at_thirty_three
#print axioms ShortPlanePencils.nine_planes_second_moment
#print axioms ShortPlanePencils.nine_planes_capacity
#print axioms ShortPlanePencils.threefold_fibre_bound
