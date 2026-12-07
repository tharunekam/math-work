import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e22528_128 : allOK edgeOK 128 22528 = true := by decide +kernel
private theorem e22656_128 : allOK edgeOK 128 22656 = true := by decide +kernel
private theorem e22784_128 : allOK edgeOK 128 22784 = true := by decide +kernel
private theorem e22912_128 : allOK edgeOK 128 22912 = true := by decide +kernel
private theorem e23040_128 : allOK edgeOK 128 23040 = true := by decide +kernel
private theorem e23168_128 : allOK edgeOK 128 23168 = true := by decide +kernel
private theorem e23296_128 : allOK edgeOK 128 23296 = true := by decide +kernel
private theorem e23424_128 : allOK edgeOK 128 23424 = true := by decide +kernel
private theorem e22528_256 : allOK edgeOK 256 22528 = true := joinOK 128 128 22528 e22528_128 e22656_128
private theorem e22784_256 : allOK edgeOK 256 22784 = true := joinOK 128 128 22784 e22784_128 e22912_128
private theorem e22528_512 : allOK edgeOK 512 22528 = true := joinOK 256 256 22528 e22528_256 e22784_256
private theorem e23040_256 : allOK edgeOK 256 23040 = true := joinOK 128 128 23040 e23040_128 e23168_128
private theorem e23296_256 : allOK edgeOK 256 23296 = true := joinOK 128 128 23296 e23296_128 e23424_128
private theorem e23040_512 : allOK edgeOK 512 23040 = true := joinOK 256 256 23040 e23040_256 e23296_256
theorem chunk22 : allOK edgeOK 1024 22528 = true := joinOK 512 512 22528 e22528_512 e23040_512
end A257926Finite.ByteData
