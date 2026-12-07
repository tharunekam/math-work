prelude
import FleetHelpers.SquareBlockBound
import FleetHelpers.SquareClip

namespace FleetHelpers.SquarePolar

/-- Every integer threshold and four nonnegative integer cycle masses satisfy the strong
square-component charge with the coefficient six on one censored face. -/
theorem rectangle (t a b c d : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    cube (pos t)-cube (pos (t-a-b-c-d)) ≤
      3*(a*sq (pos (t-b))+b*sq (pos (t-c))+c*sq (pos (t-d))+d*sq (pos (t-a)))+
      6*a*b*d :=
  rectangle_of_cube bounded t a b c d ha hb hc hd

#print axioms rectangle
end FleetHelpers.SquarePolar
