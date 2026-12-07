import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e16384_128 : allOK edgeOK 128 16384 = true := by decide +kernel
private theorem e16512_128 : allOK edgeOK 128 16512 = true := by decide +kernel
private theorem e16640_128 : allOK edgeOK 128 16640 = true := by decide +kernel
private theorem e16768_128 : allOK edgeOK 128 16768 = true := by decide +kernel
private theorem e16896_128 : allOK edgeOK 128 16896 = true := by decide +kernel
private theorem e17024_128 : allOK edgeOK 128 17024 = true := by decide +kernel
private theorem e17152_128 : allOK edgeOK 128 17152 = true := by decide +kernel
private theorem e17280_128 : allOK edgeOK 128 17280 = true := by decide +kernel
private theorem e16384_256 : allOK edgeOK 256 16384 = true := joinOK 128 128 16384 e16384_128 e16512_128
private theorem e16640_256 : allOK edgeOK 256 16640 = true := joinOK 128 128 16640 e16640_128 e16768_128
private theorem e16384_512 : allOK edgeOK 512 16384 = true := joinOK 256 256 16384 e16384_256 e16640_256
private theorem e16896_256 : allOK edgeOK 256 16896 = true := joinOK 128 128 16896 e16896_128 e17024_128
private theorem e17152_256 : allOK edgeOK 256 17152 = true := joinOK 128 128 17152 e17152_128 e17280_128
private theorem e16896_512 : allOK edgeOK 512 16896 = true := joinOK 256 256 16896 e16896_256 e17152_256
theorem chunk16 : allOK edgeOK 1024 16384 = true := joinOK 512 512 16384 e16384_512 e16896_512
end A257926Finite.ByteData
