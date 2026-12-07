import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e10240_128 : allOK edgeOK 128 10240 = true := by decide +kernel
private theorem e10368_128 : allOK edgeOK 128 10368 = true := by decide +kernel
private theorem e10496_128 : allOK edgeOK 128 10496 = true := by decide +kernel
private theorem e10624_128 : allOK edgeOK 128 10624 = true := by decide +kernel
private theorem e10752_128 : allOK edgeOK 128 10752 = true := by decide +kernel
private theorem e10880_128 : allOK edgeOK 128 10880 = true := by decide +kernel
private theorem e11008_128 : allOK edgeOK 128 11008 = true := by decide +kernel
private theorem e11136_128 : allOK edgeOK 128 11136 = true := by decide +kernel
private theorem e10240_256 : allOK edgeOK 256 10240 = true := joinOK 128 128 10240 e10240_128 e10368_128
private theorem e10496_256 : allOK edgeOK 256 10496 = true := joinOK 128 128 10496 e10496_128 e10624_128
private theorem e10240_512 : allOK edgeOK 512 10240 = true := joinOK 256 256 10240 e10240_256 e10496_256
private theorem e10752_256 : allOK edgeOK 256 10752 = true := joinOK 128 128 10752 e10752_128 e10880_128
private theorem e11008_256 : allOK edgeOK 256 11008 = true := joinOK 128 128 11008 e11008_128 e11136_128
private theorem e10752_512 : allOK edgeOK 512 10752 = true := joinOK 256 256 10752 e10752_256 e11008_256
theorem chunk10 : allOK edgeOK 1024 10240 = true := joinOK 512 512 10240 e10240_512 e10752_512
end A257926Finite.ByteData
