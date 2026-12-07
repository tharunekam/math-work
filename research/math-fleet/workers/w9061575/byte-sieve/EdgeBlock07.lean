import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e7168_128 : allOK edgeOK 128 7168 = true := by decide +kernel
private theorem e7296_128 : allOK edgeOK 128 7296 = true := by decide +kernel
private theorem e7424_128 : allOK edgeOK 128 7424 = true := by decide +kernel
private theorem e7552_128 : allOK edgeOK 128 7552 = true := by decide +kernel
private theorem e7680_128 : allOK edgeOK 128 7680 = true := by decide +kernel
private theorem e7808_128 : allOK edgeOK 128 7808 = true := by decide +kernel
private theorem e7936_128 : allOK edgeOK 128 7936 = true := by decide +kernel
private theorem e8064_128 : allOK edgeOK 128 8064 = true := by decide +kernel
private theorem e7168_256 : allOK edgeOK 256 7168 = true := joinOK 128 128 7168 e7168_128 e7296_128
private theorem e7424_256 : allOK edgeOK 256 7424 = true := joinOK 128 128 7424 e7424_128 e7552_128
private theorem e7168_512 : allOK edgeOK 512 7168 = true := joinOK 256 256 7168 e7168_256 e7424_256
private theorem e7680_256 : allOK edgeOK 256 7680 = true := joinOK 128 128 7680 e7680_128 e7808_128
private theorem e7936_256 : allOK edgeOK 256 7936 = true := joinOK 128 128 7936 e7936_128 e8064_128
private theorem e7680_512 : allOK edgeOK 512 7680 = true := joinOK 256 256 7680 e7680_256 e7936_256
theorem chunk07 : allOK edgeOK 1024 7168 = true := joinOK 512 512 7168 e7168_512 e7680_512
end A257926Finite.ByteData
