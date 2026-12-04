# Independent review: common-cutoff divisor mass

**Result: PASS for the exact internal identity.** Reviewer: `prize_scout`, independent of the author/compiler.

- Source SHA-256: `bba2f399941870e3baf610365a1458f4fc1c0157614ea20988b93a00c5f5acff`.
- Receipt SHA-256: `2872f5f3520d9a14840b38e78b2cefade0455043d8c88a1c0ddc79ca7161a1a1`.
- The recomputed source digest matches the receipt. Strict pinned Lean 4.33.1 compilation exited zero; all seven printed axiom closures contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Identity and range

Under `B^2 < n-K <= (B+1)^2` and `K<=B`, the represented predecessors are exactly `n-K,...,n-1`. Every represented `m` satisfies `B^2<m<(B+1)(B+2)`. If two complementary factors of `m` both exceed `B`, integrality and this strict upper bound force both to equal `B+1`. Thus all divisors are paired from the cutoff side except the unique central divisor when `m=(B+1)^2`.

The proof explicitly establishes disjointness of the selected small divisors and their complements, injectivity of the complement map, membership in the full divisor set, and exhaustion. Nonzero `m` follows from the strict lower square bound, so the division identities do not admit zero-divisor exceptions.

## Boundary cases

- **Square at the lower endpoint:** if `n-K=(B+1)^2` and `K>0`, the square is represented at index `K-1` and contributes one. The indicator uses `(B+1)^2<n`, so equality at the lower endpoint is included correctly.
- **Square at the excluded upper endpoint:** if `n=(B+1)^2`, the square is absent from the predecessor range and the strict indicator is zero.
- **`K=0`:** both sums and `squareShifts` are empty. The upper hypothesis becomes `n<=(B+1)^2`, forcing the indicator to zero. No positive window is assumed implicitly.
- **`B=0`:** `K<=B` forces `K=0`; the remaining hypotheses force `n=1`, consistent with the empty-window identity. In the individual thin-strip lemma, `B=0` allows only `m=1`; the cutoff is empty and the central-square correction supplies its one divisor.
- **Natural subtraction:** the lower hypothesis implies `K<n`, so all represented predecessor subtractions are positive and distinct. The singleton-index calculation for the square uses this fact explicitly.

The final scalar identity and the error-at-most-one bound follow exactly. This result supplies no lower bound for either mass, no uniform excess over the Erdős 647 budget, and no full-root solution. `CommonCutoffMass.independent-review.json` records the source/receipt integrity checks.
