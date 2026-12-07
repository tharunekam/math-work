import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e24576_128 : allOK edgeOK 128 24576 = true := by decide +kernel
private theorem e24704_128 : allOK edgeOK 128 24704 = true := by decide +kernel
private theorem e24832_128 : allOK edgeOK 128 24832 = true := by decide +kernel
private theorem e24960_40 : allOK edgeOK 40 24960 = true := by decide +kernel
private theorem e24576_256 : allOK edgeOK 256 24576 = true := joinOK 128 128 24576 e24576_128 e24704_128
private theorem e24832_168 : allOK edgeOK 168 24832 = true := joinOK 128 40 24832 e24832_128 e24960_40
theorem chunk24 : allOK edgeOK 424 24576 = true := joinOK 256 168 24576 e24576_256 e24832_168
end A257926Finite.ByteData
