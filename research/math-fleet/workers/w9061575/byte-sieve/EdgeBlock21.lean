import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e21504_128 : allOK edgeOK 128 21504 = true := by decide +kernel
private theorem e21632_128 : allOK edgeOK 128 21632 = true := by decide +kernel
private theorem e21760_128 : allOK edgeOK 128 21760 = true := by decide +kernel
private theorem e21888_128 : allOK edgeOK 128 21888 = true := by decide +kernel
private theorem e22016_128 : allOK edgeOK 128 22016 = true := by decide +kernel
private theorem e22144_128 : allOK edgeOK 128 22144 = true := by decide +kernel
private theorem e22272_128 : allOK edgeOK 128 22272 = true := by decide +kernel
private theorem e22400_128 : allOK edgeOK 128 22400 = true := by decide +kernel
private theorem e21504_256 : allOK edgeOK 256 21504 = true := joinOK 128 128 21504 e21504_128 e21632_128
private theorem e21760_256 : allOK edgeOK 256 21760 = true := joinOK 128 128 21760 e21760_128 e21888_128
private theorem e21504_512 : allOK edgeOK 512 21504 = true := joinOK 256 256 21504 e21504_256 e21760_256
private theorem e22016_256 : allOK edgeOK 256 22016 = true := joinOK 128 128 22016 e22016_128 e22144_128
private theorem e22272_256 : allOK edgeOK 256 22272 = true := joinOK 128 128 22272 e22272_128 e22400_128
private theorem e22016_512 : allOK edgeOK 512 22016 = true := joinOK 256 256 22016 e22016_256 e22272_256
theorem chunk21 : allOK edgeOK 1024 21504 = true := joinOK 512 512 21504 e21504_512 e22016_512
end A257926Finite.ByteData
