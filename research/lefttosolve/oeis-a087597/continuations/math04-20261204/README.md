# A087597: continuation of the full infinitude question

The goal is to prove that infinitely many triangular integers have a triangular decimal adjacent-digit-difference output. If the decimal digits of an integer are read in their usual order, the output concatenates the absolute differences of consecutive digits. The example 171 maps to 66; both are triangular. The registered target is `OMA.S_oeis_a087597.main : a087597Set.Infinite`.

**Status: research in progress.** No full-root candidate, new Lean run, official checker verdict, submission or acceptance is claimed for this continuation.

## Ownership and prior work

This continuation resumed the existing queue row after the earlier W07 hand-back. The claim is `lefttosolve:oeis-a087597`, run `math04-review-20261204`, generation 1, recorded at 2026-12-04T03:04:55Z in operations revision 94, commit `eb9b9818822eb81909988c028e22e2f722cc75e4`. The prior fleet snapshot was revision 1663 at `998060c901f5adb967db71d701d611a90cf17a82`; its target lease and publication intent were null and its head was rechecked immediately before the claim. Current registries determine current ownership.

The [W07 hand-back](https://github.com/tharunekam/math-work/blob/783255999afc09868a0e687579502875fe27ae01/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/READ_FIRST.md) and [manifest](https://github.com/tharunekam/math-work/blob/7fbf648048c1c7ccf84b6b75e37f8d8b8a541e26/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/research-manifest.json) are the starting checkpoint. Their downloaded copies and retrieval metadata are preserved in this packet. The [source intake](source-intake.md) distinguishes reported obstructions, checked helper facts and the unresolved root.

The earlier research excludes equal-width two-block certificates at widths 1 through 60 and several families of polynomial indices. It records much larger finite searches. Those computations are not being repeated as new progress. The continuation examines non-polynomial recurrences and unexcluded rational-periodic constructions. Any proposed infinite family must prove triangularity of both numbers and unboundedness; numerical examples alone do not discharge the target.

## Verification and publication

The exact current canonical statement bytes have not yet been fetched in this continuation. The displayed target is supported by the public problem card and the pinned W07 work. Prior standalone helpers retain their own historical source hashes and verification scope.

This workspace has no Lean runtime, and the inspected existing hosted jobs are tied to other exact targets. A complete candidate must receive a same-byte official lint and checker run from an equipped verifier, followed by independent statement and proof review. Only then may it enter the existing publisher intake with a real verdict and proof digest. No ready marker or official-checked status is created in this research checkpoint.

Sources: [OEIS A087597](https://oeis.org/A087597), [Left to Solve target](https://lefttosolve.com/p/oeis-a087597), [operations registry](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json), [fleet registry](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json).
