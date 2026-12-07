import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e12288_128 : allOK edgeOK 128 12288 = true := by decide +kernel
private theorem e12416_128 : allOK edgeOK 128 12416 = true := by decide +kernel
private theorem e12544_128 : allOK edgeOK 128 12544 = true := by decide +kernel
private theorem e12672_128 : allOK edgeOK 128 12672 = true := by decide +kernel
private theorem e12800_128 : allOK edgeOK 128 12800 = true := by decide +kernel
private theorem e12928_128 : allOK edgeOK 128 12928 = true := by decide +kernel
private theorem e13056_128 : allOK edgeOK 128 13056 = true := by decide +kernel
private theorem e13184_128 : allOK edgeOK 128 13184 = true := by decide +kernel
private theorem e12288_256 : allOK edgeOK 256 12288 = true := joinOK 128 128 12288 e12288_128 e12416_128
private theorem e12544_256 : allOK edgeOK 256 12544 = true := joinOK 128 128 12544 e12544_128 e12672_128
private theorem e12288_512 : allOK edgeOK 512 12288 = true := joinOK 256 256 12288 e12288_256 e12544_256
private theorem e12800_256 : allOK edgeOK 256 12800 = true := joinOK 128 128 12800 e12800_128 e12928_128
private theorem e13056_256 : allOK edgeOK 256 13056 = true := joinOK 128 128 13056 e13056_128 e13184_128
private theorem e12800_512 : allOK edgeOK 512 12800 = true := joinOK 256 256 12800 e12800_256 e13056_256
theorem chunk12 : allOK edgeOK 1024 12288 = true := joinOK 512 512 12288 e12288_512 e12800_512
end A257926Finite.ByteData
