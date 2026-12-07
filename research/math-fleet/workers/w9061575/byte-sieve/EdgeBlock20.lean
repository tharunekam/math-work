import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e20480_128 : allOK edgeOK 128 20480 = true := by decide +kernel
private theorem e20608_128 : allOK edgeOK 128 20608 = true := by decide +kernel
private theorem e20736_128 : allOK edgeOK 128 20736 = true := by decide +kernel
private theorem e20864_128 : allOK edgeOK 128 20864 = true := by decide +kernel
private theorem e20992_128 : allOK edgeOK 128 20992 = true := by decide +kernel
private theorem e21120_128 : allOK edgeOK 128 21120 = true := by decide +kernel
private theorem e21248_128 : allOK edgeOK 128 21248 = true := by decide +kernel
private theorem e21376_128 : allOK edgeOK 128 21376 = true := by decide +kernel
private theorem e20480_256 : allOK edgeOK 256 20480 = true := joinOK 128 128 20480 e20480_128 e20608_128
private theorem e20736_256 : allOK edgeOK 256 20736 = true := joinOK 128 128 20736 e20736_128 e20864_128
private theorem e20480_512 : allOK edgeOK 512 20480 = true := joinOK 256 256 20480 e20480_256 e20736_256
private theorem e20992_256 : allOK edgeOK 256 20992 = true := joinOK 128 128 20992 e20992_128 e21120_128
private theorem e21248_256 : allOK edgeOK 256 21248 = true := joinOK 128 128 21248 e21248_128 e21376_128
private theorem e20992_512 : allOK edgeOK 512 20992 = true := joinOK 256 256 20992 e20992_256 e21248_256
theorem chunk20 : allOK edgeOK 1024 20480 = true := joinOK 512 512 20480 e20480_512 e20992_512
end A257926Finite.ByteData
