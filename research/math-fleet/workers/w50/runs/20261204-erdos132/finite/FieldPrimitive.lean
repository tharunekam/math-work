import FieldReparamMatch

namespace Erdos132.FieldReparam

/-- The integer factor in the homogeneous Gram certificate and its fixed
positive first palette numerator. Both refer to the original, unshifted chart. -/
structure Primitive where
  factor : List Int
  leading : Int
  first : Int

def Primitive.check (h : Primitive) (r : Change) : Bool :=
  decide (0<h.leading ∧ 0<h.first ∧ 2≤h.factor.length ∧
    h.factor.getLast?=some h.leading ∧
    affine h.leading 0 r.original=h.factor.map (h.leading^(h.factor.length-2)*·) ∧
    r.oldPalette.getD 0 []=h.first::List.replicate (r.original.length-2) 0)

end Erdos132.FieldReparam
