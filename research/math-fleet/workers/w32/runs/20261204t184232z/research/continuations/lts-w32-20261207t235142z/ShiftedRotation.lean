import Mathlib

namespace Fleet661

-- Translation and scale cancellation in one Cartesian coordinate.
theorem rotation_shifted_double_difference {R : Type*} [CommRing R]
    (r s t a aa b bb : R) :
    (r+s*a-t*b)^2-(r+s*a-t*bb)^2-
      (r+s*aa-t*b)^2+(r+s*aa-t*bb)^2 =
    -2*s*t*(a-aa)*(b-bb) := by
  ring

theorem rotation_shifted_double_difference_plane {R : Type*} [CommRing R]
    (rx ry s t ax ay cx cy bx byCoord dx dy : R) :
    ((rx+s*ax-t*bx)^2+(ry+s*ay-t*byCoord)^2)-
      ((rx+s*ax-t*dx)^2+(ry+s*ay-t*dy)^2)-
      ((rx+s*cx-t*bx)^2+(ry+s*cy-t*byCoord)^2)+
      ((rx+s*cx-t*dx)^2+(ry+s*cy-t*dy)^2) =
    -2*s*t*((ax-cx)*(bx-dx)+(ay-cy)*(byCoord-dy)) := by
  ring

end Fleet661
