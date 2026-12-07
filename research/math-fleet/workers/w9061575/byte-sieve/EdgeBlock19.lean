import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e19456_128 : allOK edgeOK 128 19456 = true := by decide +kernel
private theorem e19584_128 : allOK edgeOK 128 19584 = true := by decide +kernel
private theorem e19712_128 : allOK edgeOK 128 19712 = true := by decide +kernel
private theorem e19840_128 : allOK edgeOK 128 19840 = true := by decide +kernel
private theorem e19968_128 : allOK edgeOK 128 19968 = true := by decide +kernel
private theorem e20096_128 : allOK edgeOK 128 20096 = true := by decide +kernel
private theorem e20224_128 : allOK edgeOK 128 20224 = true := by decide +kernel
private theorem e20352_128 : allOK edgeOK 128 20352 = true := by decide +kernel
private theorem e19456_256 : allOK edgeOK 256 19456 = true := joinOK 128 128 19456 e19456_128 e19584_128
private theorem e19712_256 : allOK edgeOK 256 19712 = true := joinOK 128 128 19712 e19712_128 e19840_128
private theorem e19456_512 : allOK edgeOK 512 19456 = true := joinOK 256 256 19456 e19456_256 e19712_256
private theorem e19968_256 : allOK edgeOK 256 19968 = true := joinOK 128 128 19968 e19968_128 e20096_128
private theorem e20224_256 : allOK edgeOK 256 20224 = true := joinOK 128 128 20224 e20224_128 e20352_128
private theorem e19968_512 : allOK edgeOK 512 19968 = true := joinOK 256 256 19968 e19968_256 e20224_256
theorem chunk19 : allOK edgeOK 1024 19456 = true := joinOK 512 512 19456 e19456_512 e19968_512
end A257926Finite.ByteData
