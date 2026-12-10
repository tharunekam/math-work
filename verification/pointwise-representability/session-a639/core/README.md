# Conditional Cartesian core capacity

Session: `sess-20261210-0037-a639`.

Status: source complete; the full module remains PENDING compiler, fresh kernel,
and public-theorem axiom verification. This is a generic finite counting helper,
not a registered Sun submission.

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

## Verification actually observed

Before the executor workspace disappeared, an isolated CoreProbe containing
the source through `scaled_sum_bound` compiled successfully with Lean 4.33.1,
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The strict compiler returned
exit 0 with empty stdout and stderr. Its imports were changed to direct Core
list imports so that it did not depend on the still-uncompiled generic modules.

The probe covered the first ten public theorems and all three private helper
lemmas. It did NOT cover `normalized_survivor_exists`,
`normalized_survivor_count`, `cartesian_survivor_count`, or
`cartesian_survivor_exists`. No independent kernel replay or axiom report was
completed for this scope before the workspace failure.

The current full source was reconstructed from the retained exact edit history
and preserved as an immutable Git blob after the workspace vanished. The full
source is still pending strict compilation and verification. The accompanying
`check.py` provides the intended full verification commands; it has not been
successfully run on the complete module.

Lean 4.33.1 module mode required explicit imports of `Init.ByCases` and
`Init.Data.Nat.MinMax`. The standard Core `List.flatMap` is noncomputable until
its execution implementation is imported; accordingly `grid` is declared
noncomputable. This affects code generation, not the definitional enumeration,
and adds no axiom.

## Remaining concrete obligations

The data certificate's numbers P = 494208 and W = 493473 give a deficit of
735. Applying this generic theorem to those numbers still requires actual
coordinate survivor domains, their pure-constraint lower bounds, and the local
capacities of every concrete mixed congruence. The prime/order table semantics,
interpretation of the peeling schedule, CRT reconstruction, and full registered
problem remain separate obligations. Neither this source nor its theorem names
claim those results.

The core author changed no proof files outside the assigned scope. Only
immutable unreferenced blobs were uploaded after the executor failure. The root
session controls branch updates, commits, and claims.
