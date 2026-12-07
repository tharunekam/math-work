import KernelStep
import E19Hints
import E19Layer01
import E19Layer02
namespace E19Data
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closure01 : ((List.range states01.size).all fun j =>
  E19Enum.KernelStep.rowCheck states02 (states01[j]?.getD []) (hint 1 j)) = true := by
  decide +kernel
#print axioms closure01
end E19Data
