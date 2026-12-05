prelude
import CapData
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
namespace W247.FourDirectionCap
theorem goodRootGroup8 : rootGroup8.all goodRootBlock = true := by decide +kernel
#print axioms goodRootGroup8
end W247.FourDirectionCap
