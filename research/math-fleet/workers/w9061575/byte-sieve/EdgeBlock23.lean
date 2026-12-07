import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e23552_128 : allOK edgeOK 128 23552 = true := by decide +kernel
private theorem e23680_128 : allOK edgeOK 128 23680 = true := by decide +kernel
private theorem e23808_128 : allOK edgeOK 128 23808 = true := by decide +kernel
private theorem e23936_128 : allOK edgeOK 128 23936 = true := by decide +kernel
private theorem e24064_128 : allOK edgeOK 128 24064 = true := by decide +kernel
private theorem e24192_128 : allOK edgeOK 128 24192 = true := by decide +kernel
private theorem e24320_128 : allOK edgeOK 128 24320 = true := by decide +kernel
private theorem e24448_128 : allOK edgeOK 128 24448 = true := by decide +kernel
private theorem e23552_256 : allOK edgeOK 256 23552 = true := joinOK 128 128 23552 e23552_128 e23680_128
private theorem e23808_256 : allOK edgeOK 256 23808 = true := joinOK 128 128 23808 e23808_128 e23936_128
private theorem e23552_512 : allOK edgeOK 512 23552 = true := joinOK 256 256 23552 e23552_256 e23808_256
private theorem e24064_256 : allOK edgeOK 256 24064 = true := joinOK 128 128 24064 e24064_128 e24192_128
private theorem e24320_256 : allOK edgeOK 256 24320 = true := joinOK 128 128 24320 e24320_128 e24448_128
private theorem e24064_512 : allOK edgeOK 512 24064 = true := joinOK 256 256 24064 e24064_256 e24320_256
theorem chunk23 : allOK edgeOK 1024 23552 = true := joinOK 512 512 23552 e23552_512 e24064_512
end A257926Finite.ByteData
