import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e5120_128 : allOK edgeOK 128 5120 = true := by decide +kernel
private theorem e5248_128 : allOK edgeOK 128 5248 = true := by decide +kernel
private theorem e5376_128 : allOK edgeOK 128 5376 = true := by decide +kernel
private theorem e5504_128 : allOK edgeOK 128 5504 = true := by decide +kernel
private theorem e5632_128 : allOK edgeOK 128 5632 = true := by decide +kernel
private theorem e5760_128 : allOK edgeOK 128 5760 = true := by decide +kernel
private theorem e5888_128 : allOK edgeOK 128 5888 = true := by decide +kernel
private theorem e6016_128 : allOK edgeOK 128 6016 = true := by decide +kernel
private theorem e5120_256 : allOK edgeOK 256 5120 = true := joinOK 128 128 5120 e5120_128 e5248_128
private theorem e5376_256 : allOK edgeOK 256 5376 = true := joinOK 128 128 5376 e5376_128 e5504_128
private theorem e5120_512 : allOK edgeOK 512 5120 = true := joinOK 256 256 5120 e5120_256 e5376_256
private theorem e5632_256 : allOK edgeOK 256 5632 = true := joinOK 128 128 5632 e5632_128 e5760_128
private theorem e5888_256 : allOK edgeOK 256 5888 = true := joinOK 128 128 5888 e5888_128 e6016_128
private theorem e5632_512 : allOK edgeOK 512 5632 = true := joinOK 256 256 5632 e5632_256 e5888_256
theorem chunk05 : allOK edgeOK 1024 5120 = true := joinOK 512 512 5120 e5120_512 e5632_512
end A257926Finite.ByteData
