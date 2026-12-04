# Accepted symbolic-cut audit for the exponent-seven search

Scope: read-only source and numerical-prefix audit. The accepted R2/R3 sources were read but not independently recompiled in this pass. The reported state counts are measurements of unverified generator prefixes, not Lean proof results.

## Primary source identities

- `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2.lean`: 87974 bytes, SHA256 `5c1f2175b225d0f318dcfef3bd88d73590dd3c83373b47fdc210cc6f6100c5c8`.
- `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.lean`: 70075 bytes, SHA256 `b7099fae785f1cd6619580d1fe018cd41084c3a6a386b1ff8723fc0badf2c0b6`.

R3 explicitly credits @drdedge. R2 preserves and cites the accepted ancestor path argument; any reuse must retain its original source and attribution.

## Exact applicable restrictions

1. R2 proves that 5 and 7 belong to the residual simple-prime support. Its local `m5` and `m7` proofs use `prefix_contradiction` and the unconditional `absent_five_table` / `absent_seven_table`. The argument requires the stripped 256/243 balance, primality and exclusions for the support, the three-budget bound, and a binary exponent at least 16. The claimed target has exponent at least 262.
2. In the seed-five case, R2 proves that 11 is also present. This uses the hypothesis `5 ∣ 2^a+1`, which forbids every simple successor from also supplying 5, together with `seed_without_eleven_table`. It applies to the fixed-five mode, not merely to any state containing the prime 5.
3. When 5 does not divide the seed, R2 proves that the primes supplying 5 and 7 are distinct. A state containing a simple prime p with `35 ∣ p+1` is therefore impossible in the seventeen, 257, odd-a, or High modes. The fixed-five model already forbids all successor multiples of 5.
4. R3 `NearSupportCheck.incompatible_endpoints` has the exact hypotheses: unitary perfection, 3 as the sole repeated odd prime, factorization exponent seven at 3, binary exponent at least 30, and divisibility of n by all of 13, 1291, 10663. It concludes False without additional binary residue assumptions. The proof forces the full set `{5,7,11,13,17,19,23,31,43,137,547,1291,10663}`, strips it, and invokes `no_residual` on the exact coefficient ratio `1073741824/536871387`.

## Coverage of frozen prefixes

| Prefix | Recorded and pending states | Any applicable cut | First cut roots |
|---|---:|---:|---:|
| runs/fermat257 | 20001 | 0 | 0 |
| runs/five | 20001 | 0 | 0 |
| runs/seventeen | 20000 | 0 | 0 |
| runs_v3/fermat257 | 20001 | 0 | 0 |
| runs_v3/five | 20001 | 0 | 0 |
| runs_v3/high | 20001 | 1 | 1 |
| runs_v3/seventeen | 20000 | 0 | 0 |
| runs_v4_both/five | 15160 | 0 | 0 |
| runs_v4_both/high | 13858 | 1 | 1 |

Total inspected states: 169023.

Every visited hard prefix already contains the required small primes before its lower bound passes them. No visited state has a forbidden common supplier of 5 and 7. The R3 support occurs once in each High prefix, at node 10 when 10663 is inserted; both are already closed single-node leaves. Thus these accepted facts can remove unvisited shallow branches and justify a stronger starting prefix, but they do not remove the deep bottleneck already reached by the searches.

## Relevant stronger generic infrastructure

R3 also contains `SevenFrontier.allocation`, `price_bound`, `exclude_by_price`, and `finite_cut`. They enforce disjoint use of open-prime endpoints and a total three-adic charge budget. The current independent class-product bound may count the same candidate as a worst case for several endpoints. A distinct bounded prototype is testing whether a joint multiplicative resource bound materially reduces that overcount. This is reuse of accepted mathematical infrastructure, not a claim on any descendant or a completed target.

The machine-readable audit and its exact input checkpoint hashes are in `generator/accepted_cut_coverage.json`.
