import ActivePartitions
namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem activePilot : activeChunk 17 8=true := by decide +kernel
#print axioms activePilot
end MO121687.FiniteGrid
