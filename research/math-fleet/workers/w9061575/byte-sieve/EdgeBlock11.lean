import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e11264_128 : allOK edgeOK 128 11264 = true := by decide +kernel
private theorem e11392_128 : allOK edgeOK 128 11392 = true := by decide +kernel
private theorem e11520_128 : allOK edgeOK 128 11520 = true := by decide +kernel
private theorem e11648_128 : allOK edgeOK 128 11648 = true := by decide +kernel
private theorem e11776_128 : allOK edgeOK 128 11776 = true := by decide +kernel
private theorem e11904_128 : allOK edgeOK 128 11904 = true := by decide +kernel
private theorem e12032_128 : allOK edgeOK 128 12032 = true := by decide +kernel
private theorem e12160_128 : allOK edgeOK 128 12160 = true := by decide +kernel
private theorem e11264_256 : allOK edgeOK 256 11264 = true := joinOK 128 128 11264 e11264_128 e11392_128
private theorem e11520_256 : allOK edgeOK 256 11520 = true := joinOK 128 128 11520 e11520_128 e11648_128
private theorem e11264_512 : allOK edgeOK 512 11264 = true := joinOK 256 256 11264 e11264_256 e11520_256
private theorem e11776_256 : allOK edgeOK 256 11776 = true := joinOK 128 128 11776 e11776_128 e11904_128
private theorem e12032_256 : allOK edgeOK 256 12032 = true := joinOK 128 128 12032 e12032_128 e12160_128
private theorem e11776_512 : allOK edgeOK 512 11776 = true := joinOK 256 256 11776 e11776_256 e12032_256
theorem chunk11 : allOK edgeOK 1024 11264 = true := joinOK 512 512 11264 e11264_512 e11776_512
end A257926Finite.ByteData
