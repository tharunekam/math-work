import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e1024_128 : allOK edgeOK 128 1024 = true := by decide +kernel
private theorem e1152_128 : allOK edgeOK 128 1152 = true := by decide +kernel
private theorem e1280_128 : allOK edgeOK 128 1280 = true := by decide +kernel
private theorem e1408_128 : allOK edgeOK 128 1408 = true := by decide +kernel
private theorem e1536_128 : allOK edgeOK 128 1536 = true := by decide +kernel
private theorem e1664_128 : allOK edgeOK 128 1664 = true := by decide +kernel
private theorem e1792_128 : allOK edgeOK 128 1792 = true := by decide +kernel
private theorem e1920_128 : allOK edgeOK 128 1920 = true := by decide +kernel
private theorem e1024_256 : allOK edgeOK 256 1024 = true := joinOK 128 128 1024 e1024_128 e1152_128
private theorem e1280_256 : allOK edgeOK 256 1280 = true := joinOK 128 128 1280 e1280_128 e1408_128
private theorem e1024_512 : allOK edgeOK 512 1024 = true := joinOK 256 256 1024 e1024_256 e1280_256
private theorem e1536_256 : allOK edgeOK 256 1536 = true := joinOK 128 128 1536 e1536_128 e1664_128
private theorem e1792_256 : allOK edgeOK 256 1792 = true := joinOK 128 128 1792 e1792_128 e1920_128
private theorem e1536_512 : allOK edgeOK 512 1536 = true := joinOK 256 256 1536 e1536_256 e1792_256
theorem chunk01 : allOK edgeOK 1024 1024 = true := joinOK 512 512 1024 e1024_512 e1536_512
end A257926Finite.ByteData
