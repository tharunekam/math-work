import EdgeGeneric
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem e14336_128 : allOK edgeOK 128 14336 = true := by decide +kernel
private theorem e14464_128 : allOK edgeOK 128 14464 = true := by decide +kernel
private theorem e14592_128 : allOK edgeOK 128 14592 = true := by decide +kernel
private theorem e14720_128 : allOK edgeOK 128 14720 = true := by decide +kernel
private theorem e14848_128 : allOK edgeOK 128 14848 = true := by decide +kernel
private theorem e14976_128 : allOK edgeOK 128 14976 = true := by decide +kernel
private theorem e15104_128 : allOK edgeOK 128 15104 = true := by decide +kernel
private theorem e15232_128 : allOK edgeOK 128 15232 = true := by decide +kernel
private theorem e14336_256 : allOK edgeOK 256 14336 = true := joinOK 128 128 14336 e14336_128 e14464_128
private theorem e14592_256 : allOK edgeOK 256 14592 = true := joinOK 128 128 14592 e14592_128 e14720_128
private theorem e14336_512 : allOK edgeOK 512 14336 = true := joinOK 256 256 14336 e14336_256 e14592_256
private theorem e14848_256 : allOK edgeOK 256 14848 = true := joinOK 128 128 14848 e14848_128 e14976_128
private theorem e15104_256 : allOK edgeOK 256 15104 = true := joinOK 128 128 15104 e15104_128 e15232_128
private theorem e14848_512 : allOK edgeOK 512 14848 = true := joinOK 256 256 14848 e14848_256 e15104_256
theorem chunk14 : allOK edgeOK 1024 14336 = true := joinOK 512 512 14336 e14336_512 e14848_512
end A257926Finite.ByteData
