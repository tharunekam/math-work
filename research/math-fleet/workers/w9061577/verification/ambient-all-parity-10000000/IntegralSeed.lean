import Std

namespace SquarePyramidal8782

def onCubic (x y z : Int) : Prop :=
  x^3 - x + (y^3 - y) + (z^3 - z) = 210768

theorem thirdIntegralPoint :
    onCubic (-519610) (-359882) 571748 := by
  unfold onCubic
  decide +kernel

theorem thirdIntegralPoint_even :
    (-519610 : Int) % 2 = 0 ∧ (-359882 : Int) % 2 = 0 ∧ (571748 : Int) % 2 = 0 := by
  decide +kernel

end SquarePyramidal8782

#print axioms SquarePyramidal8782.thirdIntegralPoint
#print axioms SquarePyramidal8782.thirdIntegralPoint_even
