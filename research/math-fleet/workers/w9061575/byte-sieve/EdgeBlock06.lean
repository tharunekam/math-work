import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e6144_128 : allOK edgeOK 128 6144 = true := by decide +kernel
private theorem e6272_128 : allOK edgeOK 128 6272 = true := by decide +kernel
private theorem e6400_128 : allOK edgeOK 128 6400 = true := by decide +kernel
private theorem e6528_128 : allOK edgeOK 128 6528 = true := by decide +kernel
private theorem e6656_128 : allOK edgeOK 128 6656 = true := by decide +kernel
private theorem e6784_128 : allOK edgeOK 128 6784 = true := by decide +kernel
private theorem e6912_128 : allOK edgeOK 128 6912 = true := by decide +kernel
private theorem e7040_128 : allOK edgeOK 128 7040 = true := by decide +kernel
private theorem e6144_256 : allOK edgeOK 256 6144 = true := joinOK 128 128 6144 e6144_128 e6272_128
private theorem e6400_256 : allOK edgeOK 256 6400 = true := joinOK 128 128 6400 e6400_128 e6528_128
private theorem e6144_512 : allOK edgeOK 512 6144 = true := joinOK 256 256 6144 e6144_256 e6400_256
private theorem e6656_256 : allOK edgeOK 256 6656 = true := joinOK 128 128 6656 e6656_128 e6784_128
private theorem e6912_256 : allOK edgeOK 256 6912 = true := joinOK 128 128 6912 e6912_128 e7040_128
private theorem e6656_512 : allOK edgeOK 512 6656 = true := joinOK 256 256 6656 e6656_256 e6912_256
theorem chunk06 : allOK edgeOK 1024 6144 = true := joinOK 512 512 6144 e6144_512 e6656_512
end A257926Finite.ByteData
