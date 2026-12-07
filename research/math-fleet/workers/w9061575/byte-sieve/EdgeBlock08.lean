import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e8192_128 : allOK edgeOK 128 8192 = true := by decide +kernel
private theorem e8320_128 : allOK edgeOK 128 8320 = true := by decide +kernel
private theorem e8448_128 : allOK edgeOK 128 8448 = true := by decide +kernel
private theorem e8576_128 : allOK edgeOK 128 8576 = true := by decide +kernel
private theorem e8704_128 : allOK edgeOK 128 8704 = true := by decide +kernel
private theorem e8832_128 : allOK edgeOK 128 8832 = true := by decide +kernel
private theorem e8960_128 : allOK edgeOK 128 8960 = true := by decide +kernel
private theorem e9088_128 : allOK edgeOK 128 9088 = true := by decide +kernel
private theorem e8192_256 : allOK edgeOK 256 8192 = true := joinOK 128 128 8192 e8192_128 e8320_128
private theorem e8448_256 : allOK edgeOK 256 8448 = true := joinOK 128 128 8448 e8448_128 e8576_128
private theorem e8192_512 : allOK edgeOK 512 8192 = true := joinOK 256 256 8192 e8192_256 e8448_256
private theorem e8704_256 : allOK edgeOK 256 8704 = true := joinOK 128 128 8704 e8704_128 e8832_128
private theorem e8960_256 : allOK edgeOK 256 8960 = true := joinOK 128 128 8960 e8960_128 e9088_128
private theorem e8704_512 : allOK edgeOK 512 8704 = true := joinOK 256 256 8704 e8704_256 e8960_256
theorem chunk08 : allOK edgeOK 1024 8192 = true := joinOK 512 512 8192 e8192_512 e8704_512
end A257926Finite.ByteData
