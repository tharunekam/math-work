import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e17408_128 : allOK edgeOK 128 17408 = true := by decide +kernel
private theorem e17536_128 : allOK edgeOK 128 17536 = true := by decide +kernel
private theorem e17664_128 : allOK edgeOK 128 17664 = true := by decide +kernel
private theorem e17792_128 : allOK edgeOK 128 17792 = true := by decide +kernel
private theorem e17920_128 : allOK edgeOK 128 17920 = true := by decide +kernel
private theorem e18048_128 : allOK edgeOK 128 18048 = true := by decide +kernel
private theorem e18176_128 : allOK edgeOK 128 18176 = true := by decide +kernel
private theorem e18304_128 : allOK edgeOK 128 18304 = true := by decide +kernel
private theorem e17408_256 : allOK edgeOK 256 17408 = true := joinOK 128 128 17408 e17408_128 e17536_128
private theorem e17664_256 : allOK edgeOK 256 17664 = true := joinOK 128 128 17664 e17664_128 e17792_128
private theorem e17408_512 : allOK edgeOK 512 17408 = true := joinOK 256 256 17408 e17408_256 e17664_256
private theorem e17920_256 : allOK edgeOK 256 17920 = true := joinOK 128 128 17920 e17920_128 e18048_128
private theorem e18176_256 : allOK edgeOK 256 18176 = true := joinOK 128 128 18176 e18176_128 e18304_128
private theorem e17920_512 : allOK edgeOK 512 17920 = true := joinOK 256 256 17920 e17920_256 e18176_256
theorem chunk17 : allOK edgeOK 1024 17408 = true := joinOK 512 512 17408 e17408_512 e17920_512
end A257926Finite.ByteData
