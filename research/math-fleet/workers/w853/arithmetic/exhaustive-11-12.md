# Exhaustive band-order comparison in dimensions 11 and 12

The identity is the unique minimizing band permutation at both dimensions. Its permanent is 37,154,032,517,376 in dimension 11 and 4,402,467,119,882,240 in dimension 12.

The checker places weights 1,2,… in distinct positive band positions. For any partial placement, every remaining band has weight at least the next unused weight. Fill all remaining bands with that value and compute the permanent of the resulting entrywise lower matrix. Every summand is nonnegative. A result strictly larger than the identity excludes all completions, and the subtree accounts for exactly the factorial of its number of unfilled bands. Complete orders at or below the identity are listed individually. Running every possible position of the weight one covers all legal permutations.

The recurrence for a column subset S assigns the last of the first |S| rows to each column in S in turn. It uses ordinary nonnegative integers with saturation at one above the identity value. The cap is exactly representable below 2⁵³ for n=11,12. Any intermediate multiplication or addition below the cap is exact in binary64. Any larger integer that rounds is at least 2⁵³ before rounding and remains above the cap. Saturation is valid under nonnegative integer addition and multiplication, including multiplication by zero.

Dimension 11 covers 3,628,800 band permutations in 14,477 lower-matrix checks. Dimension 12 covers 39,916,800 in 55,393. To replay a part, run `node exhaustive-bands.js 12 1`; the last argument is the band assigned weight one. The JSON contains all 21 parts.

The separate neighborhood scan at dimensions 11 through 19 tests all single transpositions, and all three-cycles through order 14. It screens by the nonnegative subset recurrence in binary64 and recomputes each of its three closest permutations over BigInt. In this limited family the outermost swap is closest at every tested size. The complete proofs for 11 and 12 use only the saturated integer enumeration described above.
