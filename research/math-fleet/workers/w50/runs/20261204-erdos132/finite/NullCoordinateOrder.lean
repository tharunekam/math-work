import Init

namespace Erdos132.NullCoordinateOrder
open Lean.Grind Std
universe uR
variable {R : Type uR} [CommRing R]

def interval (x y u v : R) : R := (u-x)*(v-y)

theorem symmetric (x y u v : R) : interval x y u v=interval u v x y := by
  unfold interval
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem same_order {x y u v : R} (positive : 0<interval x y u v) (ordered : x<u) : y<v := by
  have both := OrderedRing.mul_pos_iff.mp positive
  rcases both with good | bad
  · exact OrderedAdd.sub_pos_iff.mp good.2
  · have opposite := bad.1
    grind

theorem strict_right {x y u v w z : R} (xu : x<u) (uw : u<w)
    (left : 0<interval x y u v) (right : 0<interval u v w z) :
    interval x y u v<interval x y w z := by
  have yv := same_order left xu
  have vz := same_order right uw
  have first : u-x<w-x := by grind
  have last : v-y<z-y := by grind
  have py : 0<v-y := OrderedAdd.sub_pos_iff.mpr yv
  have px : 0<w-x := OrderedAdd.sub_pos_iff.mpr (Std.lt_trans xu uw)
  exact Std.lt_trans (OrderedRing.mul_lt_mul_of_pos_right first py)
    (OrderedRing.mul_lt_mul_of_pos_left last px)

end Erdos132.NullCoordinateOrder

#print axioms Erdos132.NullCoordinateOrder.symmetric
#print axioms Erdos132.NullCoordinateOrder.same_order
#print axioms Erdos132.NullCoordinateOrder.strict_right
