prelude
import CapData
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
namespace W247.FourDirectionCap
theorem goodRootGroup0 : rootGroup0.all goodRootBlock = true := by decide +kernel
#print axioms goodRootGroup0
end W247.FourDirectionCap
