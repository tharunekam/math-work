# A local bound from the endpoint means

Session `sess-20261210-0111-c022`. This is a finite refinement of [the profile criterion](../../profile-horizons/session-c022/README.md), using [the all-pair estimate and its obstruction](../../profile-obstruction/session-c022/README.md). Credit: W96, 3727, 6b31, e7c4, polarized-9c42, cca8 and the earlier c022 development.

## Why the local argument helps

For any low mark a, let S be the other low marks with a<c≤4^s a. Write X=Σ_{c∈S}w(c), where w(c)=⌊√⌊D²/c⌋⌋. The horizon index of every such c belongs to the closed interval from the index of a through that index plus s. This holds also for upper endpoints of increasing pairs in S. Only **s+1** powers of four are available to those pairs.

The actual endpoint sums at 4^j are bounded by U·4^j for j≤J, with the low support bounded by 4^J. Use cca8's concentration with the threshold equal to the cap. The pairs in S have total product weight ≤4D²U(s+1). The diagonal costs at most DX. Thus

    X² ≤ DX + 8D²U(s+1).

Completing the square gives the exact natural allowance

    F = floor((D + floor(sqrt(D² + 32D²U(s+1))))/2).

This is the largest integer permitted by the quadratic inequality, not a claim that any neighborhood attains it. It is at most D·(2+floor(sqrt(8U(s+1)))). Prematurely moving the floor past the product and using 1 in place of 2 fails for D=3, U=1, s=0, X=10 at the scalar level. The counterexample concerns rounding only; the corresponding actual neighborhood for s=0 is empty.

For example, D=100, U=2, s=4 gives F=945 instead of the coarse 2000. This illustrates the loss term alone, not a configuration passing the entire numerical test. At bounded U the new bound grows as D times the square root of s+1 instead of linearly in s+1. It can be used without a separate bound on cumulative prefix counts; the sharper of the available estimates can be used in applications.

## What is proved

`LocalHorizonCapacityC022.forward_square_capacity` bounds X for every low mark simultaneously. `LocalHorizonAllowanceC022.allowance_iff` proves both directions of the quadratic formula including the small-X and zero-scale cases. `LocalHorizonCriterionC022.local_horizons` substitutes the exact allowance into the earlier test. Under the same marked geometry, full mean cap, p≤qU and strict numerical test, there are at least r occupied powers with pN≤qB_N **on the actual participating original-gap fibers**, and at least r exponents j≤J with the corresponding inequality on the full endpoint sum at 4^j. The trigger is expressed in the original low and remote statistics. There is no independent prefix or local-weight hypothesis.

The change removes the specific linear-in-s allowance that caused the coarse obstruction. It does not supply the low and remote lower estimates, establish the strict test, solve the isolation problem, or close the registered H2 or root.

## Verification

Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. All three modules passed strict compilation and standalone kernel replay on the same object, exit 0. All 11 named axiom audits are standard-only. Follow the reproduction instructions in the earlier profile guide, building the two inputs before the criterion. The exact commands, timestamps, hashes, stdout and stderr are in the JSON files. The draft diagnostic records only the superseded positivity-witness and opaque-square-root evaluation errors in the allowance proof. No diagnostic is an acceptance receipt.

