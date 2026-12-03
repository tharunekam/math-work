# Independent review: exact Mersenne alignment composition

**Pass for ordinary mathematics, dependency preservation, static Lean composition and named guard fidelity. Actual pinned compilation remains pending.**

Source SHA256 `2ad0b11b846f8160f1ab1c6461555e3daa5e7225090fed87a58e49f947a8bfcd` (15598 bytes); guard SHA256 `8adde16b070d9f2012c99271d72c796966db0d13c7926673aa1e4a5f55758734` (863 bytes).

The composition closes the interface gap in the earlier generic obstruction. It proves, under the actual reduced-factorial modulus and its binary-depth conditions, that every normalized window factor is rough, is 2 modulo 3, is coprime to its index, and is pairwise coprime with the other normalized factors. Every original window term is nonsquare, and no endpoint `N=4x⁴+j` with `j<L` can satisfy the alignment.

All three dependency slices were independently compared byte-for-byte against their frozen originals. The only change is removal of each initial `import Mathlib` line; the assembled source has one consolidated import. The first two dependency files were fully inspected for the factorial, valuation and exact quotient arguments. The third retains the previously reviewed obstruction body unchanged.

The final theorem correctly links the depth output to the quotient interface and then to both obstruction declarations. Its guard preserves every premise and conclusion, including the literal factorial modulus. It is valid to omit the original route's Mersenne-divisor condition here: that condition is used for payment, while this theorem needs only alignment depth. No central-binomial premise or catalog-solution claim is introduced.

The unchanged deployed adapter's pure policy and assembly functions pass. Only `Research.Erdos396.MersenneAlignedWindow.exact_route_obstruction` and its named guard should be selected for the two actual axiom reports. The four copied public dependency declarations are reused work and should not also be queued as new results. The assembled SHA256 is `c75d16f24e836f947f367f424ef04bf0bb6835ee0d77b0e5f1e82766d7b7bec5`.

The stronger `2L` prime-count theorem, full-window divisibility and existence remain outside this helper's conclusion. No blocking findings remain; actual compiler and dependency-axiom results are separate required gates.
