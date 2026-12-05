# Ten consecutive binary positions in every even dimension

Let n≥12 be even, let M=2ⁿ−1 and let d be a unit exponent modulo M. If the one-bits of the n-bit word for d lie in ten consecutive cyclic positions, then differential uniformity four forces its Frobenius orbit to be one of the named inverse, Gold, Kasami or Bracken–Leander orbits, including compositional inverses. The same implication holds if the condition is satisfied by the word for d⁻¹. If the zero-bits of either word lie in ten consecutive positions, the conclusion follows from the [negative ten-bit classification](NEGATIVE-TEN-BIT.md).

Indeed Frobenius rotates this word, and a suitable rotation of a ten-position support is an integer between 1 and 1023. A rotation, any further removal of powers of two, and inversion of a permutation preserve differential uniformity. The zero-bit assertion uses −d modulo the all-ones modulus to turn zeros into ones.

The exact selected-root table at [d05de05d63d4c900d1c96dde6c9bb86fa4ea7b06](https://github.com/tharunekam/math-work/tree/d05de05d63d4c900d1c96dde6c9bb86fa4ea7b06/research/math-fleet/workers/w104/runs/h4-output-degrees/split-specializations) covers every odd d from 7 through 1023 prime to three. For 334 of these 339 cores the three-pair curve gives at least six roots once 2^(n/2)≥2(d−3)²(d−5)+9. The remaining five are 13, 17, 65, 241 and 257. Together with the smaller odd cores, their classification follows from the Gold and Kasami arguments in the [bounded-exponent proof](README.md). The added core 257 is Gold with index eight. When four divides n, its differential has at least 16 inputs in a nonempty fibre. When n is twice an odd integer it has the named Gold orbit.

The independent finite replay checks all 7,120 pairs left below the individual cutoffs for the 334 cores. It checks 5,629 explicit six-input fibres and 1,484 unit failures. The seven remaining pairs are listed below and all belong to the named classical families.

| n | d | Classical orbit |
|---|---|---|
| 12 | 73 | Bracken–Leander, index 3 |
| 12 | 521 | Bracken–Leander, index 3 |
| 12 | 577 | Bracken–Leander, index 3 |
| 12 | 731 | inverse Bracken–Leander, index 3 |
| 14 | 205 | inverse Kasami, index 4 |
| 14 | 319 | Kasami, index 6 |
| 14 | 979 | inverse Kasami, index 6 |

All cases use the original derivative evaluated in characteristic two. The replay validates the binary field moduli independently, checks six distinct inputs per rejection, verifies their equal outputs and regenerates the exact domain and list of exceptions. A second two-row replay covers the small exceptional restriction for the core 13.

    python3 verify.py witnesses-1023.txt.gz 1023 13 17 65 241 257
    python3 check-exceptions.py kasami13-witnesses.txt

The uncompressed witness bytes have SHA-256 fc7d83ab94d562ebdda4c5b48ca722527b6ac8d4b66130fd1a63b1a954773d3f. Compressed field data are held once in this directory.
