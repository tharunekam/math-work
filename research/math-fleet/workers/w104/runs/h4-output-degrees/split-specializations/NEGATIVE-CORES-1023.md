# Sharper eventual derivative fibre sizes for negative odd cores through 1023

For every odd integer s between 257 and 1023 with 3 not dividing s, the derivative of the inverse power x↦x^(−s), extended by zero at zero, has a fibre of at least the tabulated size in every sufficiently large even binary dimension. The 256 values are at least six. Fifty are at least 1000. The largest recorded lower bound is 2014 at s=1013. For s=511,821,925 the full generic size 2s occurs. Together with the existing 84 records through 255, the two nonoverlapping tables cover 340 negative odd cores other than the inverse. Different rows can require different dimension thresholds.

The rational map is D_s(x)/B_s(x), with numerator x^s+(x+1)^s and denominator x^s(x+1)^s. Its generic degree is 2s. The recorded irreducible output specializations are squarefree. For each specialization, binary factor degrees give the least common multiple of the residue degrees for all ordered roots at this place. The common constant degree of the full splitting field divides each of these integers, so it divides their gcd G. Selecting a subset of the roots at one specialization, of degree e, places the selected tuple in an extension of degree L given by the least common multiple of the selected binary factor degrees. Its component constant degree divides gcd(G,L). Whenever that number divides two, the component is defined over the field of four elements. The curve point bound after removing the ramified and exceptional points gives the tabulated number of distinct affine roots for some finite output in every sufficiently large even dimension. If G itself divides two the entire set of 2s roots works. The three sparse rows s=389,515,545 use unramified output specializations found in degree 13. Their certified lower bounds are 8,6,6.

Row fields, complete-fibre and selected-root descent, and independent verification of the original rational maps follow the previously archived negative-core packet. The effective six-point threshold for all negative rationals is a separate theorem. A uniform numerical threshold for the stronger tabulated bounds is not asserted here.

## Reproduction

The machine-readable gzip expands to canonical JSON, one row per s. Starting in this directory, run the following command.

```sh
python fast-factor-count-verifier.py negative-final-257-1023.json.gz
```

It reconstructs both numerator and denominator, checks the residue polynomial and squarefreeness, computes Frobenius fixed-point gcd degrees with an independent polynomial squaring operator, subtracts contributions of proper divisors, and checks every claimed multiplicity, full degree count, gcd and lcm. Its three output columns give s, eventual lower bound, and G.

| File | Size | SHA-256 |
|---|---:|---|
| Expanded JSON | 102323 bytes | bccb8d2a782f49a7f744655c789e57f0d25ceab60798e2c80570db5878b31098 |
| Gzip | 19454 bytes | da1c5daeccc965773384e8266ac4003c8165b77bc1c18567bb4efd1d5ae20525 |

The common verifier sources are verify-negative-cores.py and verify-partial-roots.py. The generator uses negative-cores.py and split-constants.py. The bytewise distinct-degree factor routine in fast-ddf.py accelerates generation, and negative-residue-repair.py recreates the extra specializations using rational-simple-witness.py. The independent kernel for verifying all factorizations uses an independently implemented linear map for squaring in the quotient polynomial ring.
