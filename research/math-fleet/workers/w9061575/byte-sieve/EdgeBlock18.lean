import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e18432_128 : allOK edgeOK 128 18432 = true := by decide +kernel
private theorem e18560_128 : allOK edgeOK 128 18560 = true := by decide +kernel
private theorem e18688_128 : allOK edgeOK 128 18688 = true := by decide +kernel
private theorem e18816_128 : allOK edgeOK 128 18816 = true := by decide +kernel
private theorem e18944_128 : allOK edgeOK 128 18944 = true := by decide +kernel
private theorem e19072_128 : allOK edgeOK 128 19072 = true := by decide +kernel
private theorem e19200_128 : allOK edgeOK 128 19200 = true := by decide +kernel
private theorem e19328_128 : allOK edgeOK 128 19328 = true := by decide +kernel
private theorem e18432_256 : allOK edgeOK 256 18432 = true := joinOK 128 128 18432 e18432_128 e18560_128
private theorem e18688_256 : allOK edgeOK 256 18688 = true := joinOK 128 128 18688 e18688_128 e18816_128
private theorem e18432_512 : allOK edgeOK 512 18432 = true := joinOK 256 256 18432 e18432_256 e18688_256
private theorem e18944_256 : allOK edgeOK 256 18944 = true := joinOK 128 128 18944 e18944_128 e19072_128
private theorem e19200_256 : allOK edgeOK 256 19200 = true := joinOK 128 128 19200 e19200_128 e19328_128
private theorem e18944_512 : allOK edgeOK 512 18944 = true := joinOK 256 256 18944 e18944_256 e19200_256
theorem chunk18 : allOK edgeOK 1024 18432 = true := joinOK 512 512 18432 e18432_512 e18944_512
end A257926Finite.ByteData
