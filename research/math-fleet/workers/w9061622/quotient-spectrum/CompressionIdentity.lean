module

public import Init

public section

namespace Erdos552.ExteriorCompression

/-- Completion of the square used to remove the exterior edge count from the
two-dimensional Gram compression. All four variables are denominator-cleared. -/
theorem squared_compression {x t b h : Int}
    (bound : (x-t)^2+b^2*h ≤ b^2*x) :
    (2*x-(b^2+2*t))^2+4*b^2*h ≤ b^2*(b^2+4*t) := by
  have id : (2*x-(b^2+2*t))^2+4*b^2*h-b^2*(b^2+4*t) =
      4*((x-t)^2+b^2*h-b^2*x) := by grind only
  omega

end Erdos552.ExteriorCompression

#print axioms Erdos552.ExteriorCompression.squared_compression
