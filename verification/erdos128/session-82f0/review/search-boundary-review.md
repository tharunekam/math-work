# Search and certificate boundary review

The completed 9/25 packet has SHA256
`0262938c8abfe746cb455947a5e9435e26ffd5a2a0f40d8e586df22e3af3f9f7`.
Its exact checks cover 11 leaves, 10 exhaustive subset-mass splits, 868 facet
product multipliers, 54 half instances, and 108 capacity duals. The independent
matrix check recomputes 1,859 matrix entries. There are no added symmetry or
weight-order assumptions. The graph is the 28-edge donor on original labels
1 through 12 and 14, with heavy set {1,2,3,4,5,6,7,9}.

## Why the old packet stops

Keeping its old rational coefficients fixed, the first right-cell residual
vanishes at alpha approximately 0.35535575599876956 (the w6 squared monomial);
the corresponding first left-cell limit is approximately 0.35551411747320293.
At 9/25, 75 of the right leaf's 91 coefficients and 60 of the left leaf's 91
coefficients are negative. This is a limit of the fixed packet, not a theorem
counterexample. The exact coefficient polynomials are preserved in
`old-polynomial-sensitivity.json`.

Seven of the nine old half families also use capacity dual bounds 2-7*alpha
or 3-7*alpha. These particular bounds stop at 5/14: the relevant capacity
slack is 3/200 at 71/200 and -1/50 at 9/25. This diagnoses the old duals; it
does not itself assert their bounds are attained under the heavy condition.
The exact per-half analysis is in `old-capacity-sensitivity.json`.

The useful new family on T={1,2,3,4,10,14} has just the two induced edges
(1,4) and (10,14). With S=T minus {10}, filling the remaining half mass at
10 gives energy `2*w1*w4 + 2*w14*(1/2-w(S))`. The symmetric alternative fills
at 14 from T minus {14}. Capacity splits on the two relevant subset masses
admit this family without any weight order. It appears in the successful
capacity-first tree.

## Generator review

The all-candidate helper removes the old 220-column and 0.11 mean-energy
restrictions. Floating point samples and optimization tolerances may miss a
candidate or delay a proof; they cannot validate a false final certificate,
because the exact verifier independently checks every capacity and coefficient.

The original reconstruction's `Fraction(np.int64)` retained fixed-width integer
numerators. Large rational duals exposed overflow during the discarded
square-first attempt. The replacement converts integer target and facet
coordinates to Python ints before constructing Fractions. Its current callers
pass only the integer vectors -I and I+e_p. This is a reconstruction repair;
it changes no mathematical premise and bypasses no exact check.

The first square-first tree was incomplete and is not a certificate. Its
arbitrary integer facets created deep trees and large denominators. The
successful 9/25 tree instead uses capacity splits and no square split.

## Explicit-square generator review

`recursive_sos.py` adds square inequalities only to the quadratic lifted
model. It never adds their linear normals to `e.bounds`. Exact reconstruction
uses distinct dual offsets for facet products, square terms and half energies.
Its exact validity predicate requires nonnegative coefficients, half-mixture
weight exactly one, and every ordinary monomial coefficient bounded by the
corresponding coefficient of mass squared divided by 25. Both capacity duals
still use only the true original graph/heavy/cell rows.

The recursion labels these leaves q and preserves the original complete closed
branch split. Approximate eigenvalues, LP objectives and dual variables guide
search only. A completed q packet still requires both exact verifiers and,
for a kernel claim, a separate Lean implementation and kernel check.

No soundness mismatch was found in these reviewed boundaries. The registered
root and the full alpha=2/5 donor obligation are not implied by 9/25 alone.
