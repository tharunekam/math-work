# Ten consecutive zero-bit positions in every even dimension

Let n≥12 be even, M=2ⁿ−1, and d a unit modulo M. If all zero bits of the n-bit word for d lie in an interval of ten cyclic bit positions, then differential uniformity four forces one of the classical exponent orbits. This also holds when the word condition is satisfied by the multiplicative inverse of d. Together with the [positive ten-bit theorem](TEN-BIT.md), either bit value may have its entire support in the short interval.

Negation modulo M complements the bits and output Frobenius rotates them. It is enough to classify all negative exponents −s with odd part at most 1023. The core one is inverse. Odd multiples of three are nonunits in even dimension. For each of the 340 remaining cores s∈[5,1023] coprime to three, put T=2s−2. The negative-power curve theorem gives six distinct ordinary inputs in every degree above the individual cutoff

    2^(n/2) ≥ 2T²(2T−3)+23.

The all-s version follows from prime-extension descent to GF(4) for the residual triple curve in the [negative rational theorem](../h4-output-degrees/split-specializations/NEGATIVE-RATIONAL-CUBIC.md). Its genus and deleted-point estimates are in the [negative-core argument](../h4-output-degrees/split-specializations/NEGATIVE-CORES.md).

Below the cutoffs there are 8,566 eligible degree–core pairs before the unit test. Exactly 1,783 are nonunits. There are 6,776 six-input exclusions: 1,932 use a witness at the ambient degree and 4,844 inherit one from a proper subfield. This uses 3,480 distinct witness rows after deduplication. For k|n, a witness in GF(2ᵏ) embeds in GF(2ⁿ), and the two positive exponent representatives of −s give the same power on this subfield, including at zero. Rows use the actual field degree k and the exponent (−s) mod (2ᵏ−1), including when s exceeds that modulus.

| n | s | Classical orbit for −s |
|---|---:|---|
| 12 | 589, 617, 841 | inverse Bracken–Leander, index 3 |
| 14 | 251 | Kasami, index 6 |
| 14 | 719 | inverse Kasami, index 6 |
| 14 | 959 | Kasami, index 4 |
| 18 | 1019 | Kasami, index 8 |

The verifier checks irreducibility of each binary field modulus before replaying the six original power derivatives. It regenerates the complete finite range and named families, checks that every used subfield degree divides its target degree and rejects any unused witness. The SHA-256 of the uncompressed witness rows is c6ed3035d12b12804d501aa4d79a89b04e9bff5fa4785b94bb2b5397b15ea49a. The classification combines an ordinary geometric proof with independently replayed finite-field arithmetic.

    python3 verify-negative-lifts.py negative-1023.txt.gz 1023
