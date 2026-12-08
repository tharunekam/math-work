prelude
import Support26407MaskModel

namespace Support26407DirectMasks
set_option maxRecDepth 8192

/-- The exact masks excluded by this test in the full arm. -/
theorem x_euler : rows .x .euler = [3, 5, 6, 7, 11, 14, 15, 19, 21, 22, 23, 27, 30, 31] := by decide +kernel

/-- The exact masks excluded by this test in the full arm. -/
theorem x_supplier : rows .x .supplier = [8, 9, 12, 13, 24, 25, 28, 29] := by decide +kernel

/-- The exact masks excluded by this test in the full arm. -/
theorem y_euler : rows .y .euler = [15, 31, 47, 55, 59, 61, 62, 63] := by decide +kernel

/-- The exact masks excluded by this test in the full arm. -/
theorem y_supplier : rows .y .supplier = [] := by decide +kernel

#print axioms x_euler
#print axioms x_supplier
#print axioms y_euler
#print axioms y_supplier
end Support26407DirectMasks
