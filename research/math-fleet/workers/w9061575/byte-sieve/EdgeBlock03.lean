import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e3072_128 : allOK edgeOK 128 3072 = true := by decide +kernel
private theorem e3200_128 : allOK edgeOK 128 3200 = true := by decide +kernel
private theorem e3328_128 : allOK edgeOK 128 3328 = true := by decide +kernel
private theorem e3456_128 : allOK edgeOK 128 3456 = true := by decide +kernel
private theorem e3584_128 : allOK edgeOK 128 3584 = true := by decide +kernel
private theorem e3712_128 : allOK edgeOK 128 3712 = true := by decide +kernel
private theorem e3840_128 : allOK edgeOK 128 3840 = true := by decide +kernel
private theorem e3968_128 : allOK edgeOK 128 3968 = true := by decide +kernel
private theorem e3072_256 : allOK edgeOK 256 3072 = true := joinOK 128 128 3072 e3072_128 e3200_128
private theorem e3328_256 : allOK edgeOK 256 3328 = true := joinOK 128 128 3328 e3328_128 e3456_128
private theorem e3072_512 : allOK edgeOK 512 3072 = true := joinOK 256 256 3072 e3072_256 e3328_256
private theorem e3584_256 : allOK edgeOK 256 3584 = true := joinOK 128 128 3584 e3584_128 e3712_128
private theorem e3840_256 : allOK edgeOK 256 3840 = true := joinOK 128 128 3840 e3840_128 e3968_128
private theorem e3584_512 : allOK edgeOK 512 3584 = true := joinOK 256 256 3584 e3584_256 e3840_256
theorem chunk03 : allOK edgeOK 1024 3072 = true := joinOK 512 512 3072 e3072_512 e3584_512
end A257926Finite.ByteData
