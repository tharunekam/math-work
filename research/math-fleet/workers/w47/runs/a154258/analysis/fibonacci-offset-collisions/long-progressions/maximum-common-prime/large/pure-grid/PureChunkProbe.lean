import PureP0Data
import PureGridSlices
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
namespace A154258.PureGrid.P0
theorem probe_one : labelOK tree 0 0 0 = true := by decide +kernel
#print axioms probe_one
theorem probe_chunk : labelChunk tree 0 0 0 = true := by decide +kernel
#print axioms probe_chunk
theorem probe_mid : labelChunk tree 0 140 15 = true := by decide +kernel
#print axioms probe_mid
theorem probe_high : labelChunk tree 0 299 29 = true := by decide +kernel
#print axioms probe_high
end A154258.PureGrid.P0
