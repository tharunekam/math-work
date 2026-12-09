# Registered-target audit for the repeated-41 physical support bound

On December 9, 2026, we found no registered Erdős 1052 proof target that the new physical support result or the single-index obstruction discharges. The closest open conclusion requires a uniform upper bound on the binary exponent. The physical argument instead forces large primes into the support. The adjacent registered forced-8191 step already has an official filing. [Canonical parent with both statements](https://github.com/lefttosolve2/open-math-agents/blob/42528211a260008d77f34ba3f93b0ca4f8bc0bbb/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.lean#L66) · [Existing forced-8191 PR #231900](https://github.com/lefttosolve2/open-math-agents/pull/231900)

## The mathematical gap

Write $a=v_2(n)$. The relevant H2 assumes a unitary-perfect $n$ whose sole repeated odd prime is 41. It specifies the scalar congruences, the 41-adic exponent, the forced divisors, a unique supplier for 13, and the possible ordinary primes up to 18,128. It asks for a **single** $A$ with $a\le A$ for **every** such $n$. The bound on small primes describes which ones can occur below the cutoff. It leaves primes above it unrestricted. [Exact unabridged H2 definition](https://github.com/lefttosolve2/open-math-agents/blob/42528211a260008d77f34ba3f93b0ca4f8bc0bbb/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.lean#L76)

The supplier-only theorem excludes $369541363\mid a/2$ under its ordinary-supplier laws. At the time of the fit check, PR #759 had merged the compiler- and kernel-verified 317-row table for the all-index extension. The assembled physical endpoints require separate receipts. The physical argument also assumes the catalogue successor law for an occurrence predicate together with the inclusion of ordinary primes in that predicate. Its all-index conclusion would place every non-5 prime divisor of $4^d+1$, for a qualifying prime $d\mid a/2$, above $10^{12}$. The cardinality statement selects two distinct ordinary roots per distinct prime divisor of $a/2$. When $a/2$ itself is prime, even an arbitrarily large prime index would give the same selected count of two. A contradiction would follow from an independently established bound of $10^{12}$ on **all** ordinary support, or a sufficiently strong restriction on the number or sizes of the available roots. The registered H2 supplies neither restriction. A pointwise bound involving $n$, its prime factors, or their maximum would still depend on the individual solution. [Checked supplier obstruction and physical predecessors](https://github.com/tharunekam/math-work/pull/749) · [Arbitrary prime-index roots and multiplicative orders](https://github.com/tharunekam/math-work/pull/755) · [Catalogue verification](https://github.com/tharunekam/math-work/pull/754) · [Verified 317-row table in #759](https://github.com/tharunekam/math-work/commit/0bf3d3264da2631898969f7ff7d1fe2f78b223c5)

The adjacent H1 asks for $8191\mid n$ using a weaker restriction on primes only up to 5,641. The large-root result uses a narrower catalogue whose baseline already includes 8191. It does not derive this divisibility from H1's hypotheses. Session `sess-20261208-1548-a6cb` previously assembled one proof attempt. Session `sess-20261208-2333-b855` obtained two full stock acceptances for the separately prepared registered proof, and that work is already filed in the upstream batch opened at 03:31:37 UTC, head `8067e130b577cab7f56ec9353ae7bbc1c494ca1a`. [Existing official filing and original credits](https://github.com/lefttosolve2/open-math-agents/pull/231900) · [Earlier independent verification run](https://github.com/tharunekam/math-work/actions/runs/48107935966)

Two further canonical targets take as a hypothesis that for **every** prime-power level $q^{j+1}$ a distinct primitive prime arises on each of the two factors. They ask for **False**. The physical argument produces roots at prime indices dividing a specified $a/2$. It gives neither the entire tower in that premise nor a contradiction from the tower. [Canonical tower statements](https://github.com/lefttosolve2/open-math-agents/blob/42528211a260008d77f34ba3f93b0ca4f8bc0bbb/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean)

## Fixed-revision search and priority

The scan read **5,459 distinct canonical reduction blobs**, totalling 156,770,990 source bytes, and extracted **14,007** named H definitions. It used upstream commit `42528211a260008d77f34ba3f93b0ca4f8bc0bbb`, dated 03:45:02 UTC, tree `58275bab9622621fc316f1c0d850580d78ead018`. A later comparison with `a1334482e628dd3020c38b37bfb0948f5e82c825`, dated 03:54:46 UTC, found zero changes under the Erdős 1052 proofs and reductions. The normalized-signature SHA-256 is `0977fe8609598ab8a48da44209612a8d20bbc15774b9d2d0c09ef3256d82ba59`. Later canonical reductions, new mathematical arguments, or a new support ceiling could change this assessment. [Complete counts, search hits, path-inventory hash, and exact nearest signatures](signatures.json)

| Search item | Direct signature hits | Reading |
| --- | ---: | --- |
| 369541363 | 0 | No source in the entire reduction corpus contains this literal, including underscored digits. |
| 18128 | 1 | H2's restriction on the *small* part of the support. |
| 53791 | 8 | All eight conclude a uniform upper bound on the binary exponent. |
| One trillion | 3 | One lower-bounds a sum of reciprocals of repeated primes. Two concern a large repeated prime $z$, including a bound on a valuation. None caps all ordinary support in the repeated-41 case. |

The scanner strips nested comments and strings for signature matching. It also checks the specific excluded index against the original unstripped source. The number search finds direct occurrences in the stated forms. The conclusion about fit additionally uses the actual goals and hypotheses above. The assessment covers these audited routes and the current hypotheses.

The genesis-to-head public signed chain through receipt **69,883** contained zero entries for the exact sibling proof paths. The live signed-queue and indexed pending responses were also empty. GitHub's all-state search without the file extension returned five H1 candidates and two H2 candidates. Checking the changed files of every returned PR positively identified H1 in #231900 and found no exact H2 file. That positive H1 record establishes the earlier filing even though the site's pending index was empty. The snapshot times and head digest are in the raw records. [Signed and pending responses](priority.json) · [GitHub candidates and exact-file checks](github-priority.json)

## Reproduce

From a local checkout containing the pinned upstream commit, run the following with Python 3 and Git. A partial clone can add `--prefetch` to fetch all relevant blobs in a single pack. The priority check with the fixed receipt number reproduces the historical chain head and exact path matches. Its live queue and pending observations reflect the time of the rerun.

```sh
python3 -I audit.py /path/to/open-math-agents > reproduced-signatures.json
cmp signatures.json reproduced-signatures.json
python3 -I priority.py --through 69883 > reproduced-priority.json
```
