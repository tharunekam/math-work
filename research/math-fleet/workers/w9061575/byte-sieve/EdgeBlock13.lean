import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e13312_128 : allOK edgeOK 128 13312 = true := by decide +kernel
private theorem e13440_128 : allOK edgeOK 128 13440 = true := by decide +kernel
private theorem e13568_128 : allOK edgeOK 128 13568 = true := by decide +kernel
private theorem e13696_128 : allOK edgeOK 128 13696 = true := by decide +kernel
private theorem e13824_128 : allOK edgeOK 128 13824 = true := by decide +kernel
private theorem e13952_128 : allOK edgeOK 128 13952 = true := by decide +kernel
private theorem e14080_128 : allOK edgeOK 128 14080 = true := by decide +kernel
private theorem e14208_128 : allOK edgeOK 128 14208 = true := by decide +kernel
private theorem e13312_256 : allOK edgeOK 256 13312 = true := joinOK 128 128 13312 e13312_128 e13440_128
private theorem e13568_256 : allOK edgeOK 256 13568 = true := joinOK 128 128 13568 e13568_128 e13696_128
private theorem e13312_512 : allOK edgeOK 512 13312 = true := joinOK 256 256 13312 e13312_256 e13568_256
private theorem e13824_256 : allOK edgeOK 256 13824 = true := joinOK 128 128 13824 e13824_128 e13952_128
private theorem e14080_256 : allOK edgeOK 256 14080 = true := joinOK 128 128 14080 e14080_128 e14208_128
private theorem e13824_512 : allOK edgeOK 512 13824 = true := joinOK 256 256 13824 e13824_256 e14080_256
theorem chunk13 : allOK edgeOK 1024 13312 = true := joinOK 512 512 13312 e13312_512 e13824_512
end A257926Finite.ByteData
