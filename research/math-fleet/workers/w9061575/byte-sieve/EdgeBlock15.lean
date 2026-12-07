import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e15360_128 : allOK edgeOK 128 15360 = true := by decide +kernel
private theorem e15488_128 : allOK edgeOK 128 15488 = true := by decide +kernel
private theorem e15616_128 : allOK edgeOK 128 15616 = true := by decide +kernel
private theorem e15744_128 : allOK edgeOK 128 15744 = true := by decide +kernel
private theorem e15872_128 : allOK edgeOK 128 15872 = true := by decide +kernel
private theorem e16000_128 : allOK edgeOK 128 16000 = true := by decide +kernel
private theorem e16128_128 : allOK edgeOK 128 16128 = true := by decide +kernel
private theorem e16256_128 : allOK edgeOK 128 16256 = true := by decide +kernel
private theorem e15360_256 : allOK edgeOK 256 15360 = true := joinOK 128 128 15360 e15360_128 e15488_128
private theorem e15616_256 : allOK edgeOK 256 15616 = true := joinOK 128 128 15616 e15616_128 e15744_128
private theorem e15360_512 : allOK edgeOK 512 15360 = true := joinOK 256 256 15360 e15360_256 e15616_256
private theorem e15872_256 : allOK edgeOK 256 15872 = true := joinOK 128 128 15872 e15872_128 e16000_128
private theorem e16128_256 : allOK edgeOK 256 16128 = true := joinOK 128 128 16128 e16128_128 e16256_128
private theorem e15872_512 : allOK edgeOK 512 15872 = true := joinOK 256 256 15872 e15872_256 e16128_256
theorem chunk15 : allOK edgeOK 1024 15360 = true := joinOK 512 512 15360 e15360_512 e15872_512
end A257926Finite.ByteData
