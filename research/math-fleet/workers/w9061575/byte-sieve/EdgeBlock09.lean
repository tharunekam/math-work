import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e9216_128 : allOK edgeOK 128 9216 = true := by decide +kernel
private theorem e9344_128 : allOK edgeOK 128 9344 = true := by decide +kernel
private theorem e9472_128 : allOK edgeOK 128 9472 = true := by decide +kernel
private theorem e9600_128 : allOK edgeOK 128 9600 = true := by decide +kernel
private theorem e9728_128 : allOK edgeOK 128 9728 = true := by decide +kernel
private theorem e9856_128 : allOK edgeOK 128 9856 = true := by decide +kernel
private theorem e9984_128 : allOK edgeOK 128 9984 = true := by decide +kernel
private theorem e10112_128 : allOK edgeOK 128 10112 = true := by decide +kernel
private theorem e9216_256 : allOK edgeOK 256 9216 = true := joinOK 128 128 9216 e9216_128 e9344_128
private theorem e9472_256 : allOK edgeOK 256 9472 = true := joinOK 128 128 9472 e9472_128 e9600_128
private theorem e9216_512 : allOK edgeOK 512 9216 = true := joinOK 256 256 9216 e9216_256 e9472_256
private theorem e9728_256 : allOK edgeOK 256 9728 = true := joinOK 128 128 9728 e9728_128 e9856_128
private theorem e9984_256 : allOK edgeOK 256 9984 = true := joinOK 128 128 9984 e9984_128 e10112_128
private theorem e9728_512 : allOK edgeOK 512 9728 = true := joinOK 256 256 9728 e9728_256 e9984_256
theorem chunk09 : allOK edgeOK 1024 9216 = true := joinOK 512 512 9216 e9216_512 e9728_512
end A257926Finite.ByteData
