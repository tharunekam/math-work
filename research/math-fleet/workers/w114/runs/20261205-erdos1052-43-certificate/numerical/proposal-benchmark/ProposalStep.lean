import MathFleet.W114.ProposalInputs
import MathFleet.W114.ProposalHint

namespace MathFleet.W114.ProposalBench
open MathFleet.W114.ZeroThree

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem sampleStep : audit compositeTest true = true := by decide +kernel

end MathFleet.W114.ProposalBench
