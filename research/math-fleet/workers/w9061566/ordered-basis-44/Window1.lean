import Cell
namespace E28Examples
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem chunk_4 : chunk 4 = true := by decide +kernel
theorem chunk_5 : chunk 5 = true := by decide +kernel
theorem chunk_6 : chunk 6 = true := by decide +kernel
theorem chunk_7 : chunk 7 = true := by decide +kernel
end E28Examples
