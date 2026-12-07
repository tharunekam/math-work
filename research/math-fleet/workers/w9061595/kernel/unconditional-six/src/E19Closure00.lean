import KernelStep
import E19Hints
import E19Layer00
import E19Layer01
namespace E19Data
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closure00 : ((List.range states00.size).all fun j =>
  E19Enum.KernelStep.rowCheck states01 (states00[j]?.getD []) (hint 0 j)) = true := by
  decide +kernel
#print axioms closure00
end E19Data
