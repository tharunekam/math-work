# Checkpoint sixteen — exact projection compatibility and arithmetic controls

JSP-000550 (Erdős 677) is **not solved**. There is no complete Lean proof, Justin prize submission, acceptance or original-solution merge. The full length-five product ratios 4/3 and 3 were excluded earlier; the other five ratios and arbitrary lengths remain unresolved. The following are verified advances on the same claimed problem.

## One new kernel-checked iff theorem

For any two disjoint intervals, of possibly different positive lengths, a prime power q divides the gcd of their LCMs exactly when there is a compatible pair of projected sums and differences. The inequalities 2n<s-d<=2(n+k), 2m<s+d<=2(m+l) and the two divisibilities 2q|(s-d), 2q|(s+d) recover the original owners. For q>=k+l-1 there is at most one multiple in each projected block; the two quotients must have equal parity. The test works for powers of two. [Proof and examples](../all-length/COMPATIBLE_PROJECTION.md), Lean source, checker output and direct prerequisite hashes are supplied. A finite implementation compared 1,836,765 tests across 52,479 interval pairs with exact gcds and LCMs. The iff theorem is proved by Lean independently of these comparisons. This brings the lane to **31 kernel-checked research files**.

## Actual quadratic trace, and the distinction between cohomology and Selmer lifts

For coefficient six, an explicit point at quartic parameter -153 in the unramified quadratic extension has trace B40, is not fixed by conjugation, and its difference with its conjugate maps to -B43. It is outside the integral sum of the invariant and anti-invariant point groups; its double is in that sum. The PARI replay checked exact group-law and field identities in both models with zero stderr, in 26.44 seconds. The nonzero known class b is therefore a genuine Selmer corestriction. [Detailed argument](../ratio-six/TWIST_TRANSFER.md) also explains the unconditional existence of an unrestricted cohomological norm lift, including how a scalar correction enforces the cubic norm-square condition. Local Selmer conditions on a new lift still matter. The check for b is a control, not a certificate for c or h40; the latter would bear on the intended pairing.

A different coefficient-six norm representative eliminates quadratic ramification at the dyadic place of index 12. The new local discriminant exponents are 0,6. Its thirteen odd-valuation primes still include one of norm 51913. Independent replay of its full data confirms the local and global identities. This change of representative does not solve the final norm equation.

## What 436 principal relations establish

In the degree-36 number field for coefficient two, exact replays verified the first 212 principal norms, split residues, orbit calculations and analytic comparison. Of these, 208 have nonzero measured Steinberg projection; each has a private outside prime of norm exponent one. This proves none of their nonempty projected products has all valuations even away from S. The four easy degree-six S-units have zero projected class. The analytic test does not give the desired class-number bound.

A larger targeted batch of 436 elements includes relations that cancel successively designated prime ideals. Exact reduction identifies Frobenius orbits at 193 shared or repeated primes and accounts for 615 private primes. Raw and projected outside-valuation ranks are both 432; the kernel of either map on these 436 coefficient vectors consists precisely of the four known easy unit vectors. The best displayed nonzero projected branch retains seven outside ideals over 17,53,59,349,449,1061. This sample gives no estimate of the full class or Selmer group and no rank upper bound. The norms, prime decomposition tables, orbit labels and independent elimination transcripts are preserved.

## Coefficient-two ruling and bounded search

Three verified integral quartics and the 31 nonempty subset sums of each Jacobian's five points give 93 smooth square-discriminant quadrics with smooth plane sections. The invertible transformation for the specific H2 pencil over mask 8404992 reduces a conic to a norm equation with absolute coefficient norms -5118 and 611302. The verifier checked the 93 determinant and pencil identities and the full ternary transformation. Local solubility of the original cover supplies local points on its ambient quadric; the Hasse principle and square discriminant split that quadric. An auxiliary plane-section point is not a point on the original intersection. This checkpoint certifies the reduction, not a missing genus-one point.

The public Magma run on integral model 8404992 confirmed the input, then timed out in unconditional minimisation. A second program skipped minimisation and genuinely searched the model at Bound=1, DenominatorBound=2, NPrimes=40. It returned an empty set in its finite search; no global conclusion follows, and GRH was enabled only for discovery. One browser-editor run repeated the older coefficient-six program and is identified as a duplicate in the raw receipt, not counted as a new experiment. Fresh-tab program readbacks verified the actual subsequent inputs.

## Reproduce and continue

The fourteenth source archive contains eleven independent CAS/Python replay receipts and their full stdout, plus the distinct exact trace replay, Lean receipt and finite projection controls. The branch keeps prior versions. Research ownership remains issue 59 and the operations lease. The official prize catalog's “No” verification flag does not exclude future complete contributions; see the linked participation rules. Pending exact factorization, new targeted unit searches and changed embeddings should be assessed against their own proof receipts.
