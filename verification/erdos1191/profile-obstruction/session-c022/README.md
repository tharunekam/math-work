# Which separations are impossible for the coarse test?

Session `sess-20261210-0111-c022`. Finite necessary conditions for the [joint sufficient criterion](../../profile-horizons/session-c022/README.md). This analysis excludes a parameter range for that test, **not** a range of true endpoint means. It reuses the W96, 3727, 6b31, e7c4, polarized-9c42, c022 and cca8 developments.

**Use this rejection test before running a parameter search.** For H,K,m positive and the indicated marked geometry, every passing numerical test requires W > 2F. With the fallback F=4(s+1)D, H≤4^J and full endpoint means bounded by U at those powers, it further requires

    8(s+1) · (8(s+1)−1) < 8 U (J+1).

For example, J=63 and U=2 give U(J+1)=128. Already s=4 yields 5·39=195, which rules out the coarse test. Passing this necessary check alone proves no sufficiency. For bounded U it restricts s to order at most √(J+1), excluding s proportional to J. Use sharper estimates for F when studying larger separations. The restriction is not a refutation of the conditional profile theorem or of a competing argument.

## Proof and scope

1. Distinct original positive gaps determine their marked endpoints. Disjoint remote blocks put each remote positive gap into at most one block. With n=Σ|Rᵢ|, Z=Σ|Rᵢ|² this gives Z≤n+2H. For the low weights w≤M we get W²≤V+2HM² by separating diagonal and ordered distinct pairs.
2. For K≥1 the number Q of bins satisfies QK≥H. If W≤2F, the nW² contribution is absorbed by Qn(V+2KM²) and the remaining 2HW² by 4QKWF. This contradicts the strict test even before adding its nonnegative horizon term. This step needs no endpoint-mean cap and no assumption about the prefix density.
3. For all increasing low pairs, not only participating pairs, the assigned-horizon estimate gives W²≤DW+8D²U(J+1). Now TD<W implies T(T−1)<8U(J+1) for T≥1 by comparing (TD)((T−1)D) with W(W−D). Take T=8(s+1) for the coarse fallback.

The source files are `HorizonBlockCapacityC022.lean`, `HorizonPairCapacityC022.lean` and `CoarseHorizonObstructionC022.lean` in lemmas/. Each was strictly compiled and then replayed with leanchecker on the same object. All six final calls exited 0. Twelve public axiom audits report only the approved standard set. The JSON records bind source/object hashes, exact commands, environment, stdout/stderr, compiler and dependencies. Two superseded diagnostics retain the private arithmetic normalization issue and the corrected bin-count rewrite. Use the same build setup as the joint criterion above. No source change to the criterion or the upstream submissions.

The critical open work is a sharp forward-weight estimate with the required incidence slack and a compatible treatment of the output offset scale. Neither the registered H2 nor the root is resolved.

