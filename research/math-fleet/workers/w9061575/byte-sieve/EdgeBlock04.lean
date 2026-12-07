import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e4096_128 : allOK edgeOK 128 4096 = true := by decide +kernel
private theorem e4224_128 : allOK edgeOK 128 4224 = true := by decide +kernel
private theorem e4352_128 : allOK edgeOK 128 4352 = true := by decide +kernel
private theorem e4480_128 : allOK edgeOK 128 4480 = true := by decide +kernel
private theorem e4608_128 : allOK edgeOK 128 4608 = true := by decide +kernel
private theorem e4736_128 : allOK edgeOK 128 4736 = true := by decide +kernel
private theorem e4864_128 : allOK edgeOK 128 4864 = true := by decide +kernel
private theorem e4992_128 : allOK edgeOK 128 4992 = true := by decide +kernel
private theorem e4096_256 : allOK edgeOK 256 4096 = true := joinOK 128 128 4096 e4096_128 e4224_128
private theorem e4352_256 : allOK edgeOK 256 4352 = true := joinOK 128 128 4352 e4352_128 e4480_128
private theorem e4096_512 : allOK edgeOK 512 4096 = true := joinOK 256 256 4096 e4096_256 e4352_256
private theorem e4608_256 : allOK edgeOK 256 4608 = true := joinOK 128 128 4608 e4608_128 e4736_128
private theorem e4864_256 : allOK edgeOK 256 4864 = true := joinOK 128 128 4864 e4864_128 e4992_128
private theorem e4608_512 : allOK edgeOK 512 4608 = true := joinOK 256 256 4608 e4608_256 e4864_256
theorem chunk04 : allOK edgeOK 1024 4096 = true := joinOK 512 512 4096 e4096_512 e4608_512
end A257926Finite.ByteData
