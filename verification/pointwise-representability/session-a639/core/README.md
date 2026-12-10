# Conditional Cartesian core capacity

Session: `sess-20261210-0037-a639`.

Status: VERIFIED as a generic finite counting helper. The complete exact module
passed strict Lean 4.33.1 compilation, all 14 named public-theorem axiom audits,
and independent fresh kernel replay in hosted run 48448446477. This research
module is not a registered Sun submission and does not solve the original
conjecture.

The source `SunCoreCapacityA639.lean` imports the previously owned generic digit
and nonuniform union-bound modules. It uses only Lean Core modules.

## Domain and conclusion

`grid choices indices` explicitly enumerates the finite Cartesian product of
the lists `choices i`, in coordinate-list order. `rectangle test indices xs`
tests every coordinate of a vector against the corresponding Boolean test.
Wrong-length vectors are rejected. Counts retain list-position multiplicity;
`grid_nodup` proves distinctness when each coordinate list is duplicate-free.

For each coordinate, let A be its actual list length, let L > 0 be a lower
bound for that length, and let B be the actual count accepted by one row's
coordinate test. If B <= cap, then

    L * B <= min L cap * A.

This inequality holds because B <= A when L <= cap, and because L <= A
and B <= cap otherwise. Multiplication gives the normalized capacity of an
actual rectangle. `rectangle_count` proves the exact factorization of its
accepted-vector count, rather than assuming that factorization.

Let P be the product of coordinate lower bounds. For each mixed row, its
normalized numerator is the product of min L cap; let W be the sum of those
numerators over all rows. `cartesian_survivor_count` proves that at least P-W
actual enumerated vectors avoid every row whenever W <= P and the stated
coordinate bounds hold. `cartesian_survivor_exists` supplies an avoiding vector
when W < P. No independence or disjointness between different rows is assumed.

The quantitative argument is integral. If H is the sum of actual individual
row counts and A is the full grid size, normalized capacities give P*H <= W*A.
Since P <= A, multiplying the deficit P-W by this size bound gives
P*(H + (P-W)) <= P*A. Cancellation and the existing nonuniform union bound then
give the actual survivor lower bound.

## Public theorem names

All are in namespace `SunCoreCapacityA639`:

- coordinate_ratio
- product_mono
- product_positive
- product_ratio
- grid_length
- grid_vector_length
- grid_nodup
- rectangle_count
- rectangle_ratio
- scaled_sum_bound
- normalized_survivor_exists
- normalized_survivor_count
- cartesian_survivor_count
- cartesian_survivor_exists

## Verification of the complete module

The [hosted run](https://github.com/tharunekam/math-work/actions/runs/48448446477)
checked the exact committed source at
[2882236bd19b53a7b6a36465e176a75ef3558218](https://github.com/tharunekam/math-work/blob/2882236bd19b53a7b6a36465e176a75ef3558218/lemmas/SunCoreCapacityA639.lean).
Its source Git blob is `6051b4aaed6da6dff3dc43c63834c9f6b0984c54`;
the 15,714 source bytes have SHA-256
`91236a1bf8c75ee7966929b0d0f09746956825b5168632af9d835c3c0afb9906`.

The exact compiler was Lean 4.33.1, release commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The official Linux release archive
was authenticated against SHA-256
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
Compilation used all four strict flags:

```text
-DwarningAsError=true -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=4096
```

| Stage | Observed result |
| --- | --- |
| Full Core module compilation | Exit 0 in 0.384 seconds; empty stdout and stderr. |
| Named theorem audit | All 14 names and their types were present in the successful combined 47-name audit. Every transitive axiom belongs to `propext`, `Classical.choice`, or `Quot.sound`. |
| Independent kernel replay | `leanchecker --fresh --verbose lemmas.SunCoreCapacityA639` exited 0 in 5.664 seconds, printed the exact fresh-replay module marker, and had empty stderr. |
| Source and object binding | The committed source, submitted source, compiled objects, complete logs, and receipt hashes were authenticated by the verifier and reviewed independently. |

The complete compiled `.olean` has SHA-256
`e40e106446d990497cf698c8b9a29b9b27d6980198777911e13e9d346bb7f571`.
Its private and server objects were also preserved. Fresh replay loads the
full imported environment and checks the declarations independently of elaboration.

The [complete original artifact and evidence packet](../accepted-linux/README.md) preserves the raw logs, all four source files, compiled objects and independent audits. The original complete machine-readable receipt is also preserved as math-work
Git blob `938c793846a72d8c1655377256ba41c46790a5c2`, 50,711 bytes, SHA-256
`1da1a20267645f0c7ec60fcebb83080648288dc043dc47c94a7145151173e2c9`.
The run covered Generic, Composition, Core, and Certificate in dependency order.
It records `official_checker_run: false` and
`registered_problem_solved: false`: these are research helper checks.

The earlier local first-ten-theorem probe and later full-module observations
remain historical evidence. The local executor disappeared before its raw
archive was exported. The hosted run above independently reproduces all the
Core checks and supplies the complete raw artifact; the earlier reconstructed
controller receipt is not presented as a raw archived local receipt.

Lean 4.33.1 module mode requires explicit imports of `Init.ByCases` and
`Init.Data.Nat.MinMax`. The standard Core `List.flatMap` is noncomputable until
its execution implementation is imported; accordingly `grid` is declared
noncomputable. This affects code generation, not the definitional enumeration,
and introduces no axiom.

## Remaining concrete obligations

The data certificate's numbers P = 494208 and W = 493473 give a deficit of
735. Applying this generic theorem to those numbers still requires actual
coordinate survivor domains, their pure-constraint lower bounds, and the local
capacities of every concrete mixed congruence. The prime/order table semantics,
interpretation of the peeling schedule, CRT reconstruction, and full registered
problem remain separate obligations. Neither this source nor its theorem names
claim those results.

The core author changed no proof files outside the assigned scope. The root
session controls branch updates, commits, and claims. This documentation update
changes no Lean source or theorem signature.
