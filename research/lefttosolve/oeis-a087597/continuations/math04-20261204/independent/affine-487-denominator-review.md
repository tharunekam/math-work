# Three additional affine denominators divisible by 487

I checked the three subsequent cyclic-denominator rows for 4,383, 13,149 and 5,357. Each is outside both the 511–4,000 selector and the three separately chosen decimal-pattern denominators of the 40-row review. The same reduced-numerator argument and fixed-slope scope apply. [Endpoint criterion and proof of coverage](affine-leading-denominator-review.md)

| Reduced denominator \(d\) | Factorization | \(\operatorname{ord}_{d^2}(10)\) | Eligible remainders | Relevant rotation orbits | Square cyclic denominators |
|---:|---|---:|---:|---:|---:|
| 4,383 | \(3^2\cdot487\) | 486 | 3,195,207 | 13,149 | 0 |
| 13,149 | \(3^3\cdot487\) | 486 | 28,756,863 | 118,341 | 0 |
| 5,357 | \(11\cdot487\) | 5,346 | 6,508,755 | 2,435 | 0 |
| **Total** | | | **38,460,825** | **133,925** | **0** |

Direct modular exponentiation gives \(10^{486}=1\bmod487^2\). I checked the listed orders modulo each entire \(d^2\) by verifying the exponent and every exponent obtained by dividing it by a prime factor. In all three groups ten is a nonsquare unit. Each orbit therefore contains exactly half its length in eligible remainders. The independently computed \(\varphi(d^2)/4\) eligible residues in each row give all three reported orbit counts.

A freshly compiled copy of the pinned GMP program returned zero for each denominator with empty stderr. Its entire output row, including the checksum and empty survivor list, matched the corresponding stored JSON object. The three cases therefore give three more all-reduced-numerator obstructions for a square real endpoint. Together with the preceding computation this gives 43 distinct denominators and 110,238,194 eligible remainders in 140,337 orbits. This does not cover every multiple of 487. The registered A087597 question remains open.

| Reviewed item | SHA-256 |
|---|---|
| [Three additional rows](../affine-positive/wieferich-487-cycles.json) | 84dc5c95f4df814394cae6a750addebde8df5db129f07c0b3107c169af6f6988 |
| [Cyclic denominator program](../affine-positive/cyclic_denominator.cpp) | ba027cdca5b9da261632b370e35d03d01dc641ea9c42aecd9f069f3559ac3ab5 |
| [Affine construction note, cyclic-denominator section](../affine-positive/affine-construction.md) | e993cc09d920c6171504d5b7e0a8c377318c07a6e3e7abc23b4e294ec32629e5 |
| [Earlier 40-row review](affine-leading-denominator-review.md) | 4e01821eec51072c07fc1ad0923b0107fad1d47370edc4df6622a6006bc3005c |
