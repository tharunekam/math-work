import W390SevenLinkBlocks

namespace W390SevenStats

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem links_77021 (chunk : Fin 32) : linkBlock 77021 chunk.val = true := by
  fin_cases chunk <;> decide +kernel

end W390SevenStats
