# JSP-000550 / Erdős 677: active research checkpoint

**The original problem remains unsolved by this lane.** This checkpoint contains
actual kernel-checked research lemmas, exact searches, and an independently
implemented witness validator. It is not a complete-solution or prize submission.

## Exact original target and ownership

For natural n,m and positive k, set M(n,k)=lcm(n+1,...,n+k). Prove or refute:

    m >= n+k  ==>  M(m,k) != M(n,k).

Source: https://www.erdosproblems.com/677 . Current Formal Conjectures source:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean

The immutable source blob observed at selection was
303699d56147eb8edd96b0c493dd2b1e53af23e3. The latest source still labels the full
theorem research-open. A finite counterexample must preserve positive equal
lengths and disjointness. An unequal-length equality or overlap does not count.

This session owns the independent w12 lane and the exact original research
scope recorded in https://github.com/tharunekam/math-work/issues/59 . The owner
explicitly superseded the historical ten-worker cap. Existing active target
claims remain respected; in particular JSP-000899 belongs to the active w05 run.

## What has actually been checked

* `lean/CenteredFive.lean` proves the centered length-five product identity, its
  exact quadratic in the square of the common scale, and the necessary square
  discriminant identity. The scale equivalence holds for every nonzero integral
  scale, without a numerical height cutoff.
* `lean/ScaleMonotonicity.lean` proves strict decrease of positive paired-root
  ratios and their finite products, hence uniqueness of squared scale on the
  valid positive domain. The mapping from this lemma to the centered-product
  search is also reviewed mathematically; the entire Python implementation is
  not a Lean-certified program.
* `lean/Transport.lean` proves necessary prime-power transfer, difference-LCM
  divisibility, per-term row constraints, and exclusion of a prime power from
  the later interval of a hypothetical collision. These constraints do not
  exclude all possible collisions.

* `lean/CenteredFiveBound.lean` proves, for every real centered product
  solution with x>=3 and the required root range, the strict inequality
  0<alpha-y/x<2/x^2. This includes the smallest natural center x=3.

* `lean/IntervalDefect.lean` proves the exact all-length product/LCM defect
  identity and derives all seven length-five equations from the official
  `Finset.lcmInterval` equality.
* `lean/CollisionApproximation.lean` connects that equality to the seven
  irrational fifth roots and the approximation bound. With center gcd at
  least two, it also proves that the reduced ratio is a regular convergent.
* `lean/DeterminantStrip.lean` proves the integer strip inequalities, outward
  rounding, congruence, and progression inclusion used by the new search.

* `lean/ScaleWindow.lean` proves the general paired-product AM-GM window.
* `lean/ScaleDivisibility.lean` derives d^2<48q from the actual length-five
  LCM equality, where d is any common center scale and q the earlier reduced
  center. The gcd specialization is included.
* `lean/BoundedFive.lean` proves the original disjoint length-five inequality
  for reduced denominator at most eight, with unrestricted starts and common
  scale. Its finite predicate is evaluated by the Lean kernel.

All ten files were executed by Lean 4.33.1. Receipts bind unchanged source
hashes to exit zero and the actual axiom logs. The printed declarations depend
only on subsets of `propext`, `Classical.choice`, and `Quot.sound`.

## Exact counterexample search

The search centers the consecutive product and fixes a reduced rational
direction. For k=5, a quadratic calculation checks every positive integral
scale in that direction. For general k, pairing opposite roots gives a
strictly decreasing ratio, so exact integer doubling and bisection locate the
only possible admissible integral scale. Every candidate is checked against
the original LCM equality with arbitrary-precision integers.

The committed runs cover lengths 5 through 22 and 30,388,422 generated rational
directions. They found zero disjoint product-equation solutions and zero LCM
counterexamples. These general runs do not establish coverage of all rational
directions up to their numerical denominator bounds.

## Independently reviewed length-five exclusion

The separate argument in `c/K5_APPROXIMATION.md`, audited in
`review/K5_COVERAGE_AUDIT.md`, proves the following bounded computational result:

    k=5 and (n+3)/gcd(n+3,m+3) <= 10^60  ==>  no disjoint LCM collision.

All positive integral scales are included; there is no bound on the common
factor of the two centers. Thus it also excludes every n<=10^60-3 for k=5,
without imposing an upper bound on m. It does not exclude larger reduced
denominators or solve the unrestricted conjecture.

The independent implementation `review/k5_coverage_check.py` isolates the
seven fifth roots with integer arithmetic, verifies the common continued-
fraction prefixes and tail guards, enumerates the exact neighbor families
from Worley's Theorem 1, and solves the scale quadratics exactly. Its receipt
records 5,321 required directions and six positive scales, all overlapping.
The analytic inequality and the full LCM-to-approximation reduction have
passed Lean. The original continued-fraction checker uses Worley's theorem;
the new independent determinant-strip checker below removes that dependency.
Neither finite computation is an end-to-end Lean certificate. No priority
claim is made for the bound.

From this directory, reproduce the independent calculation with:

    python3 review/k5_coverage_check.py --out replay-k5-coverage.json

The pending Magma driver is separately labelled unexecuted and makes no
successful rational-point completeness claim.

Both exact search-script versions are archived. Every receipt names a source
SHA-256 and the matching script. The independent validator uses its own Euclidean
algorithm rather than trusting the candidate search. Its controls reject real
LCM equalities with unequal lengths or overlap, and its finite comparisons
check the scale calculations against direct multiplication.

## Reproduction

Pinned environment:

* Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
* Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
* Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

In that pinned Formal Conjectures checkout with its dependencies built, execute
`lake env lean /absolute/path/to/lean/CenteredFive.lean`, and likewise for
`ScaleMonotonicity.lean`, `Transport.lean`, and `CenteredFiveBound.lean`. Each source prints its key theorem
axioms. The executed checks used the same compiler and pinned built imports
directly, under a shared lock; no build or checkout mutation was performed.

The Python scripts require Python 3 and SymPy. Each search receipt contains the
exact length, rational root precision, neighborhood coefficient bound, and
denominator bound. The two immutable scripts accept the same command flags.
For example, from the search directory:

    python3 structured_lcm_search_v1.py --length 5 --digits 150 --denominator-digits 60 --coefficients 12 --out replay-k5.json

## Prior work and publication boundary

Prior partial work includes Left to Solve reductions and Danesh–Bianchetti,
*Prime-Power Transport and a Three-Site Reduction* (2026):
https://ijmttjournal.org/archive/IJMTT-V72I9P101 . Their paper explicitly leaves
the general conjecture open. We claim no ownership or priority over these
earlier mathematical facts. The static catalog flag alone does not establish
priority for any future proof.

Only a complete original proof or counterexample, with faithful statement
review and actual verification, will advance to the Justin submission process.
No Justin PR, organizer acceptance, upstream merge, or award is represented by
this checkpoint. Research continues from the exact artifacts preserved here.

## Complete finite-direction searches and unbounded subcases

`complete-search/SCALE_WINDOW.md` proves a two-sided AM-GM scale window.
An exact determinant-strip enumeration then covers every possible primitive
direction below the declared denominator bound, without using a theorem
classifying continued fractions. Rational convergents only improve its speed.
The reviewer checked the formulas and source and replayed the independent
controls (424 ratio runs, 26,894 directly enumerated necessary fractions,
11,730 scale comparisons). The separate length-five cross-check recovered
exactly the earlier six overlapping product roots.

The complete new runs exclude disjoint product solutions, and hence LCM
collisions, for every length 5 through 25 with primitive center denominator
at most 10^60, at every positive integral scale. For odd k the center is
n+(k+1)/2; for even k it is 2n+k+1. Reducing the ratio of the two centers
defines the denominator. All necessary coefficient ratios were covered.
The completed runs cover 63,039 necessary coefficient cases and 111,958,208 directions. These counts include 676 at length five, 35,489,028 at lengths 6–22, and 76,468,504 at lengths 23–25.

There is also complete ratio coverage for lengths 23–25 through denominator
10^6. The lengths 25–100 run covers only its 12 sampled coefficient ratios
per length, through denominator 10^30; it must not be read as covering all
ratios at those lengths. Details and exact parameters are in `status.json`.

`theory/POWER_RATIO_DESCENT.md` proves an effective unbounded-height reduction
when the coefficient ratio is an appropriate proper power. The eight direct
cases are independently verified and contain only two overlapping product
solutions. This closes those particular ratio cases at all heights, while
leaving the primitive ratios and the full original conjecture open.

For cross-file Lean replay, compile `CenteredFiveBound.lean` and
`IntervalDefect.lean` to adjacent `.olean` files before checking
`CollisionApproximation.lean`, with that directory on `LEAN_PATH`. The exact
imported source and object hashes are recorded in its dependency receipt.
The remaining sources can be checked independently against the pinned imports.

Larger JSON receipts are gzip-compressed losslessly. `COMPRESSION.json` binds
each archive to the SHA-256 and byte size of its original JSON; decompress
with Python's `gzip` module or a standard gzip reader. Compressed files are
receipts, not opaque proof claims. Scripts and mathematical arguments remain
plain text and include reproduction commands.

## Exactly proved original-statement subcase

The theorem `JSP550Bounded.disjoint_five_of_reduced_den_le_eight` is an actual
Lean proof of the original inequality with k=5 and the stated reduced-
denominator hypothesis <=8. It imposes no numerical hypothesis on n, m or
the common scale. Its small denominator bound is separate from the much
larger mathematically reviewed Python computation through 10^60.

For complete local-import replay compile the following in dependency order,
writing adjacent `.olean` files and keeping the source directory on `LEAN_PATH`:

1. `CenteredFive.lean`, `CenteredFiveBound.lean`, `IntervalDefect.lean`.
2. `CollisionApproximation.lean`, `ScaleDivisibility.lean`.
3. `BoundedFive.lean`.

The other four checked files have no imports from this packet. The packaged
independent Python replays have timestamped exit-zero receipts and original
stdout logs under `review/`. The small `a/` directory preserves the original
relative import layout used by the immutable comparison script.
