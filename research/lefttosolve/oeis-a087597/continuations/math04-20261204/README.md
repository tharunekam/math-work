# A087597: continuation of the full infinitude question

The goal is to prove that infinitely many triangular integers have a triangular decimal adjacent-digit-difference output. If the decimal digits of an integer are read in their usual order, the output concatenates the absolute differences of consecutive digits. The example 171 maps to 66; both are triangular. The registered target is `OMA.S_oeis_a087597.main : a087597Set.Infinite`.

**Status: research in progress.** No full-root candidate, new Lean run, official checker verdict, submission or acceptance is claimed for this continuation.

## Reviewed mathematical progress

The following are ordinary mathematical results with independently reviewed arguments. Their scope is narrower than the infinitude target. The proofs involving Siegel's or Ridout's theorem are not accompanied here by Lean formalizations of those dependencies.

- [Fixed decimal templates](pell/sparse-exponents.md): for any fixed collection of words with affine repetition counts, infinitely many simultaneous triangular successes imply success for every sufficiently large parameter. The proof reduces sparse powers to integral points on a fixed curve. It gives no effective cutoff.
- [Extremal size](pell/extreme-pell.md) and [lower scale](pell/scale-bound.md): the sharp supremum of D(m)/m for positive integers is 33/70. For each positive epsilon, every sufficiently large triangular input satisfies D(m) > m^(1/2-epsilon); the exponent one half is sharp. These are constraints on possible solutions, not proofs that there are infinitely many.
- [Fixed crossed recurrences](pell/crossed-closure.md): writing x^2=8m+1 and y^2=8D(m)+1, no one fixed choice of positive u,v and signs s,t can produce an unbounded valid orbit through x'=4u*q*y+s*x, y'=4v*q*x+t*y with q=10^digits(m). Individual extensions can succeed. The proof does not cover a rule whose parameters change between steps.
- [Exact transfer calculations](construction/variable-width-transfers.md) and [rational endpoint restrictions](cyclic/endpoint-review.md) record additional precisely bounded exclusions and their reproducible computations. A variable-width input example is recorded separately in [variable-word.md](cyclic/variable-word.md); its output has not been proved triangular infinitely often.

The [independent review](independent/pell-and-transfer-review.md) identifies the exact reviewed source hashes and distinguishes mathematical arguments from finite computations. Diagnostic suffix computations and other auxiliary files are research evidence only. Historical W07 helper Lean sources retain their original attribution and their own source hashes. Their existing receipt is referenced rather than represented as a new run.

## Current constructive opening

The earlier W07 work excludes integer-polynomial index families, but it does **not** exclude every genuine denominator-three index P(10^k)/3. Some leading coefficients and endpoint patterns survive; the published cubic, quartic and quintic searches cover specified finite scopes. The current positive investigation seeks an exact polynomial-square identity in an unexcluded class, or a variable-parameter construction outside the fixed crossed recurrence. Finding one candidate still requires a full digit-identity proof, growth, exact statement comparison, and an official same-byte Lean check.

## Ownership and prior work

This continuation resumed the existing queue row after the earlier W07 hand-back. The claim is `lefttosolve:oeis-a087597`, run `math04-review-20261204`, generation 1, recorded at 2026-12-04T03:04:55Z in operations revision 94, commit `eb9b9818822eb81909988c028e22e2f722cc75e4`. The prior fleet snapshot was revision 1663 at `998060c901f5adb967db71d701d611a90cf17a82`; its target lease and publication intent were null and its head was rechecked immediately before the claim. Current registries determine current ownership.

The [W07 hand-back](https://github.com/tharunekam/math-work/blob/783255999afc09868a0e687579502875fe27ae01/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/READ_FIRST.md) and [manifest](https://github.com/tharunekam/math-work/blob/7fbf648048c1c7ccf84b6b75e37f8d8b8a541e26/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/research-manifest.json) are the starting checkpoint. Their downloaded copies and retrieval metadata are preserved in this packet. The [source intake](source-intake.md) distinguishes reported obstructions, checked helper facts and the unresolved root.

The earlier research excludes equal-width two-block certificates at widths 1 through 60 and several families of polynomial indices. It records much larger finite searches. Those computations are not being repeated as new progress. The continuation examines non-polynomial recurrences and unexcluded rational-periodic constructions. Any proposed infinite family must prove triangularity of both numbers and unboundedness; numerical examples alone do not discharge the target.

## Verification and publication

The exact current canonical statement bytes have not yet been fetched in this continuation. The displayed target is supported by the public problem card and the pinned W07 work. Prior standalone helpers retain their own historical source hashes and verification scope.

This workspace has no Lean runtime, and the inspected existing hosted jobs are tied to other exact targets. A complete candidate must receive a same-byte official lint and checker run from an equipped verifier, followed by independent statement and proof review. Only then may it enter the existing publisher intake with a real verdict and proof digest. No ready marker or official-checked status is created in this research checkpoint.

Sources: [OEIS A087597](https://oeis.org/A087597), [Left to Solve target](https://lefttosolve.com/p/oeis-a087597), [operations registry](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json), [fleet registry](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json).
