# Independent evenness proof for the exact upstream definition

The standalone `UnitaryEvenness.lean` proves `Erdos1052.W36.even_of_isUnitaryPerfect_independent`: every natural number satisfying the exact upstream `IsUnitaryPerfect` definition is even. It does not invoke the unfinished upstream evenness theorem.

## Argument

The product formula first shows that a unitary-perfect number has at least two complete prime-power components. An empty component set has successor product one and cannot satisfy the balance. For a singleton component `q`, the balance would imply `q+1=2q`, hence `q=1`, contradicting that every component exceeds one. In particular, `n=1` is rigorously excluded; the file also contains a separate exact `not_isUnitaryPerfect_one` lemma.

If `n` were odd, each complete component would be odd. With `r` components, the successor product is divisible by `2^r`; the balance makes this a divisor of `2n`. Coprimality with odd `n` then gives `2^r ∣ 2`, so `r≤1`, contradicting `r≥2`.

The file also proves that two belongs to `n.primeFactors` and that the binary exponent `n.factorization 2` is strictly positive.

## Verification

SHA256: `44f45f6ac21cc5927deef216754b60be0f1691e7221993fbc52530166e703694`. Exact pinned upstream import. Command and complete compiler output are stored in `UnitaryEvenness.receipt.json`. Exit status **0**, with no warnings or errors. All printed axiom reports lie within `[propext, Classical.choice, Quot.sound]`; no `sorryAx` occurs.

This establishes a structural consequence of unitary perfection. The full finiteness target remains unresolved and no root acceptance or publication-ready status is claimed.
