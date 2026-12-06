import W390SevenLinkBlocks

namespace W390SevenStats

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem links_77135 (chunk : Fin 32) : linkBlock 77135 chunk.val = true := by
  fin_cases chunk <;> decide +kernel

end W390SevenStats
