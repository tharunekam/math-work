import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e2048_128 : allOK edgeOK 128 2048 = true := by decide +kernel
private theorem e2176_128 : allOK edgeOK 128 2176 = true := by decide +kernel
private theorem e2304_128 : allOK edgeOK 128 2304 = true := by decide +kernel
private theorem e2432_128 : allOK edgeOK 128 2432 = true := by decide +kernel
private theorem e2560_128 : allOK edgeOK 128 2560 = true := by decide +kernel
private theorem e2688_128 : allOK edgeOK 128 2688 = true := by decide +kernel
private theorem e2816_128 : allOK edgeOK 128 2816 = true := by decide +kernel
private theorem e2944_128 : allOK edgeOK 128 2944 = true := by decide +kernel
private theorem e2048_256 : allOK edgeOK 256 2048 = true := joinOK 128 128 2048 e2048_128 e2176_128
private theorem e2304_256 : allOK edgeOK 256 2304 = true := joinOK 128 128 2304 e2304_128 e2432_128
private theorem e2048_512 : allOK edgeOK 512 2048 = true := joinOK 256 256 2048 e2048_256 e2304_256
private theorem e2560_256 : allOK edgeOK 256 2560 = true := joinOK 128 128 2560 e2560_128 e2688_128
private theorem e2816_256 : allOK edgeOK 256 2816 = true := joinOK 128 128 2816 e2816_128 e2944_128
private theorem e2560_512 : allOK edgeOK 512 2560 = true := joinOK 256 256 2560 e2560_256 e2816_256
theorem chunk02 : allOK edgeOK 1024 2048 = true := joinOK 512 512 2048 e2048_512 e2560_512
end A257926Finite.ByteData
