import KernelStep
import E19Hints
import E19Layer02
import E19Layer03
namespace E19Data
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closure02 : ((List.range states02.size).all fun j =>
  E19Enum.KernelStep.rowCheck states03 (states02[j]?.getD []) (hint 2 j)) = true := by
  decide +kernel
#print axioms closure02
end E19Data
