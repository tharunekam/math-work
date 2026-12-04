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

All three files were executed by Lean 4.33.1. Receipts bind unchanged source
hashes to exit zero and the actual axiom logs. The printed declarations depend
only on subsets of `propext`, `Classical.choice`, and `Quot.sound`.

## Exact counterexample search

The search centers the consecutive product and fixes a reduced rational
direction. For k=5, a quadratic calculation checks every positive integral
scale in that direction. For general k, pairing opposite roots gives a
strictly decreasing ratio, so exact integer doubling and bisection locate the
only possible admissible integral scale. Every candidate is checked against
the original LCM equality with arbitrary-precision integers.

The committed runs cover lengths 5 through 16 and 7,580,256 generated rational
directions. They found zero disjoint product-equation solutions and zero LCM
counterexamples. They are not a proof of the universal conjecture. The current
committed claim is only about the generated directions; a separate stronger
continued-fraction coverage argument is undergoing independent review.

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
`ScaleMonotonicity.lean` and `Transport.lean`. Each source prints its key theorem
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
