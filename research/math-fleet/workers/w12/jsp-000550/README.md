# JSP-000550 / Erdős 677 — w12 checked research

**The original conjecture remains unresolved.** This packet preserves actual
Lean theorems, exact computational exclusions, independent verification, and
the remaining proof gap. No complete-solution PR, organizer acceptance,
upstream merge, or prize is claimed.

For `M(n,k)=lcm(n+1,...,n+k)`, the target is
`k>0` and `n+k<=m` imply `M(n,k)!=M(m,k)`, for all natural n,m,k.
Primary target: https://www.erdosproblems.com/677 .
Claim and coordination: https://github.com/tharunekam/math-work/issues/59 .

## Current results and exact scope

| Result | Scope | Evidence |
|---|---|---|
| Original five-term inequality | Reduced center denominator <=10^60; starts and common scale unrestricted | `lean/FiveDenominator60.lean`; kernel-checked and rebuilt from source |
| General coefficient restriction | Every positive length; a collision gives coprime 0<a<b, ab divides lcm(1,...,k)/k, and aP(m,k)=bP(n,k) | `lean/GeneralDefect.lean` |
| Periodic and extremal defect formulas | Every positive length; necessary structural facts, not a contradiction | `lean/PeriodicDefect.lean`, `lean/ExtremalDefect.lean` |
| All-length denominator exclusion | Reduced doubled-center denominator <=9, at every scale | `all-length/DENOMINATOR_NINE.md`; exact computational certificates plus published prime estimates |
| Unrestricted finite exclusion | Every disjoint pair with later start m<2,898,242; every positive length and earlier start | `all-length/UNRESTRICTED_BOX.md`; two independent full computations, both independently rebuilt and rerun |
| Global location bounds | Any counterexample must have m>24,000k and m-n>65k+1; an additional strip around center ratio 2 is excluded | Same mathematical proof and exact constant checks |
| All coefficients through length 25 | Reduced center denominator <=10^60; every common scale | 63,039 coefficient cases and 111,958,208 exact directions; lengths above 5 are not an end-to-end Lean theorem |
| Proper-power coefficient subcases | All 22 admissible cases through length 25, at every height | `theory/POWER_RATIO_DESCENT.md` and the finite-cutoff join receipt |
| Five-term transport restriction | All 25 cross cells must be occupied; each packet exceeds 10^167 | `theory/K5_FULL_SUPPORT.md`, exact polynomial certificates and complete finite tails |

The two five-term square-class restrictions are recorded in
`theory/K5_SQUARE_CLASSES.md` and `theory/PAIR_PRODUCT_CLASSES.md`. They constrain
the remaining full-support case; they do not exclude it.

## Verification

There are 26 checked Lean sources in `lean/`, each with an actual exit-zero
receipt, exact source hash, and axiom log under `receipts/`. All printed
axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`.
The final bounded theorem uses no unproved mathematical hypothesis beyond
its displayed natural-number assumptions. Its Boolean certificates use
`decide +kernel`.

The bounded proof has a separate 16-module clean replay from an empty
temporary directory. All source hashes and all rebuilt `.olean` hashes match
the first build. `c/K5_CLEAN_REPLAY.json` records the second execution and
`c/K5_CERTIFICATE_MANIFEST.json` records the exact dependency graph. Compiled
objects are not included; the source-only replayer recreates them.

The primary agent independently rebuilt and reran the complete q<=6 and
q=8,9 computations, both complete unrestricted finite methods, and the
fixed-slope divisor/scale controls. It also checked the published prime
theorems and their endpoint conditions. These receipts and the review are
under `review/`. Mathematical verification of these computational results
is distinct from Lean kernel verification.

## Reproduction and history

Start at `reproduction/README.md`. The lossless archive preserves the exact
relative paths and all large raw receipts needed by the scripts. It also
saves exploratory research notes; those notes do not enlarge the theorem
scopes listed above. The archive manifest and the packet's `MANIFEST.json`
record exact bytes and hashes.

Earlier generated-direction searches remain under `search/` as historical
records. The first eight proper-power certificates remain under `theory/`;
the source-layout archive contains the later all-22 extension. The unexecuted
Magma driver remains labelled pending. No Magma completeness result has
been inferred or claimed.

The complete original statement still needs a proof or a genuine disjoint
equal-length counterexample. The full-support tail is a mathematical gap,
not a pending merge or a completed prize submission.

## Later checked results

`lean/ProjectionInterval.lean` proves four all-length natural-number theorems. A collision's common LCM divides the LCM of the positive owner differences and also the initial LCM times the corresponding binomial coefficient. It follows that

`(m+1)^k <= (k-1)! * lcm(1,...,2k-1) * choose(m-n+k-1,2k-1)`.

The primary agent rebuilt this new source independently; the compiled hash matched the first build. The general analytic argument and previously verified prime/finite-search inputs now force **m-n>65k+1** for any collision. This final numerical separation is a reviewed mathematical result, not an end-to-end Lean theorem.

For length five and coefficient ratio 4/3, **every collision must lift to one explicit elliptic curve over a degree-six field**. A certified field/S-unit calculation gives 262,144 squareclasses; complete necessary local filters leave exactly one. Two independent reviews reproduce the reduction, including a five-residue-disk verification. The curve has known overlapping controls. Its disjoint integer lifts remain unresolved. Read `number-field/NORM_4_3.md` and `number-field-review/FOUR_THIRDS_REVIEW.md` for the exact remaining obligation.

The genus-two rank lower bounds, endomorphism certificates, and the plane-quintic rational two-torsion obstruction are recorded with independent arithmetic checks. They constrain methods and possible points; they do not prove the original conjecture. Later cyclic-subgroup and pencil experiments retain their stated limited scope.

The separate selection audit checked current original sources and previous submissions. It found no second complete, tractable, priority-clean target. It did not claim another problem. The finite-cover feasibility result for JSP-000234 is a separate partial audit and is not submitted as a solution.

The audited rank-code notes include an actual false negative in a randomized upstream local test and specify deterministic settings and certification requirements. No numerical rank upper bound is credited in this checkpoint. The current rank computation lives outside this frozen snapshot until it produces a checked result.
