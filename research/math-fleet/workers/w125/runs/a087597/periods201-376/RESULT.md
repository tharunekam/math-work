# Every upper-block width from 201 through 376 is excluded

For each integer `201≤w≤376`, the registered H2 endpoint condition has no nonconstant upper word, for any upper prefix, any lower period or prefix, and either parity of the block scale. Taken together with the independent checks at widths 1–100 and 101–200 and the obstruction to constant upper words, this raises the minimum possible primitive upper width to **377**. [Widths 1–100](../../../h2-screen/README.md) · [Widths 101–200 and endpoint derivation](../periods101-200/RESULT.md) · [Constant upper obstruction](../canonical-binding/H2_CONSTANT_UPPER.md)

| Exact replay quantity | Count |
| --- | ---: |
| Completely factored values of `10ʷ−1` | 176 |
| Small primes proved by Lucas certificates | 3,610 |
| Additional primes proved by elliptic certificates | 554 |
| Largest square-divisor root | 333 |
| Squareclass-tagged endpoint rows tested | 79,414 |
| Surviving nonconstant words | 0 |

## Arithmetic verification

The file `factors.json` records prime exponents. The five `ecpp-*.json` shards are PARI/GP 2.17.2 elliptic-curve primality certificates, and `lucas.json` supplies complete recursive Lucas proofs for their terminal primes and the small factors. The verifier reconstructs the modular group law and exact Hasse threshold at each elliptic step. It checks all 176 product identities and then enumerates the exact necessary endpoint classes using both squareclasses 2 and 5. The archived receipt records every width separately. An independent second implementation read the base-ten edge sums from the opposite direction and matched all 176 width-specific counts, square-divisor roots and survivor sets. [Primality and endpoint verifier](../periods101-200/replay.py)

The public repunit tables supplied factor candidates. Their correctness is established by the included product identities and certificates. The first subsequent width, 377, has not been covered by this packet. Its accessible factor table entry contains an unresolved composite cofactor. [Repunit tables for widths 201–300](https://stdkmd.net/nrr/repunit/tm.cgi?p=3&t=1) · [Widths 301–400](https://stdkmd.net/nrr/repunit/tm.cgi?p=4&t=1)

Run `python3 -I replay.py` with both this directory and the sibling `periods101-200` directory present. Compare the output byte for byte with `receipt.json`. The result restricts the proposed block construction. Infinitude of A087597 remains open.
