import CommonPrimeTest
open A257926Finite.Legendre
set_option maxRecDepth 32768 in
theorem sampleLargePrime : Nat.Prime 258678281 := CommonPrimeTest.certify 258678281 (by decide +kernel)
#print axioms sampleLargePrime
