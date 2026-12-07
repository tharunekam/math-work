import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e0_128 : allOK edgeOK 128 0 = true := by decide +kernel
private theorem e128_128 : allOK edgeOK 128 128 = true := by decide +kernel
private theorem e256_128 : allOK edgeOK 128 256 = true := by decide +kernel
private theorem e384_128 : allOK edgeOK 128 384 = true := by decide +kernel
private theorem e512_128 : allOK edgeOK 128 512 = true := by decide +kernel
private theorem e640_128 : allOK edgeOK 128 640 = true := by decide +kernel
private theorem e768_128 : allOK edgeOK 128 768 = true := by decide +kernel
private theorem e896_128 : allOK edgeOK 128 896 = true := by decide +kernel
private theorem e0_256 : allOK edgeOK 256 0 = true := joinOK 128 128 0 e0_128 e128_128
private theorem e256_256 : allOK edgeOK 256 256 = true := joinOK 128 128 256 e256_128 e384_128
private theorem e0_512 : allOK edgeOK 512 0 = true := joinOK 256 256 0 e0_256 e256_256
private theorem e512_256 : allOK edgeOK 256 512 = true := joinOK 128 128 512 e512_128 e640_128
private theorem e768_256 : allOK edgeOK 256 768 = true := joinOK 128 128 768 e768_128 e896_128
private theorem e512_512 : allOK edgeOK 512 512 = true := joinOK 256 256 512 e512_256 e768_256
theorem chunk00 : allOK edgeOK 1024 0 = true := joinOK 512 512 0 e0_512 e512_512
end A257926Finite.ByteData
