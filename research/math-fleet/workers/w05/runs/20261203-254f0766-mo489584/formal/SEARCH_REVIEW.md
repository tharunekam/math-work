# Independent review of the finite prefix search

Reviewed file: `coin/combinatorial/search.py`. The reviewer did not modify it.
Scope: mathematical completeness of its branching and soundness of every
pruning rule. This review supplies no Lean acceptance claim.

## Conclusion

For inputs `k ≥ 0`, `0 < r < 2^k`, a horizon at least `A = 2^k+r`, positive
budget, and positive keep limit, the search retains every finite prefix of a
positive infinite denomination set satisfying the exact root hypotheses and
having first nonbinary denomination A. Its pruning rules are necessary
conditions, so complete exhaustion with **no survivor** rules out that one
fixed first-deviation pair `(k,r)` at that horizon, conditional on the Python
implementation being executed correctly.

The program is not a proof certificate. No result for a finite list of `(k,r)`
establishes the universally quantified root theorem.

## Inductive state invariant

A state `(n, coins, reps)` has made every membership decision below n.
`coins` is strictly increasing, positive, contains 1, and lies below n.
`reps[j]` is the unique minimum-cardinality multiset for j, for every j<n,
written as a sorted tuple. All already-due next-coin requirements are satisfied.
Every previously observed positive difference has multiplicity at most two,
and the doubled-step obstruction has not occurred.

The fixed binary prefix initializes this invariant. Because 0<r<2^k, inserting
A gives a valid next coin after B=2^k without skipping the growth deadline.

## Why the dynamic program is complete

Any shortest representation of n contains some coin c. Removing c leaves a
shortest representation of n-c: otherwise replacing the remainder by a shorter
one would shorten the representation of n. By the state invariant that shorter
total has exactly one minimum representation, namely `reps[n-c]`.

Therefore every minimum representation of n occurs among
`sorted(reps[n-c] + (c,))` as c ranges over the current coins at most n. Taking
the minimum length and deduplicating sorted tuples enumerates precisely all
minimum multisets, despite storing only one representation at earlier totals.
It does not lose representations arising from different orderings.

Positive denominations are essential: later coins greater than n cannot alter
representations of n. That is why a detected tie is a permanent obstruction
unless n itself is inserted as a coin at this step.

## Why both branches are complete

- **Include n.** If its arithmetic constraints allow it, the new singleton
  `(n,)` is automatically the unique shortest representation of n. All existing
  coins are positive and strictly smaller, so no other singleton sums to n.
  Every smaller total keeps its previous representations.
- **Exclude n.** This is allowed exactly when the existing coins give one
  minimum multiset and `n < 2*coins[-1]`. If n equals twice the last coin, omitting
  it would leave no possible next coin at most twice that last coin. The next
  deadline cannot already have been passed: the equality case was never
  skippable in its predecessor state.

Every full admissible S follows its own include/exclude choice at each n.
Consequently a search tree that has no remaining state and no horizon-reaching
leaf excludes all admissible S with that fixed prefix.

## Arithmetic pruning

### Third occurrence of a difference

`dif[d]` counts unordered distinct pairs `(a,b)` already present with b-a=d.
When the new largest coin x is added, each older coin a creates exactly one
new pair at d=x-a. Distinct a give distinct d, so the test `dif[d] >= 2` detects
exactly a third occurrence caused by this insertion.

R2's proved `no_three_equal_steps` makes this impossible under UniqueSSR and
unbounded gaps: three pairs at the same d>0 generate a tail arithmetic
progression. The six elements need not be distinct; only the three lower
endpoints must be distinct, as they are here.

### Doubled step

For a previous a and d=x-a, if d and 2d are already coins and a≥2d, then adding
x=a+d violates R1's public `no_doubled_step`. This is exactly the condition used
by the code, including the non-strict inequality on a.

### `new_doubled_step`

This final branch is redundant for reachable states. If x is the new largest
coin, no previous a can satisfy `a >= x`. Therefore its `any(...)` predicate is
always false. Removing it would not change results; retaining it causes no
unsound pruning. The other possibilities where x would newly play the role of
d or 2d in a forbidden configuration are also impossible with all other coins
strictly below x.

## What each output means

| Output | Interpretation |
| --- | --- |
| `dead_at: A` with an arithmetic reason | The mandatory first extra coin already violates a proved necessary rule. |
| `exhausted: true` and empty `survivors` | Complete finite tree elimination for this `(k,r)` and horizon, subject to implementation trust. |
| Nonempty `survivors` | These finite prefixes meet all tested necessary conditions. They are not infinite solutions and are not evidence of a counterexample. |
| `exhausted: false`, empty survivors | Incomplete run; generally node budget exhaustion. No exclusion conclusion. |
| `exhausted: false`, nonempty survivors | Search stopped after reaching the keep limit or budget; other branches may remain. |
| `last_dead` | One diagnostic leaf only. It does not certify the other branches. |

**`exhausted: true` by itself is insufficient.** An independently crosschecked
case `(k,r,horizon)=(3,5,18)` returns `exhausted: true` with one survivor. This
only says all branches through that finite horizon have been visited.

The `last_dead['tie']` name can be misleading: it may contain only one
representation when excluding n failed because of the growth deadline rather
than nonunique SSR. A certificate should record the skip obstruction explicitly.

Inputs are not validated. Negative k, out-of-range r, a horizon below A,
nonpositive budget, or nonpositive keep should not be treated as meaningful
mathematical runs. `maxn` is merely the largest popped state and may be
`horizon+1`; it is not a proven uniform contradiction bound. Set iteration makes
the order of the two diagnostic representations noncanonical, but does not
affect pruning or completeness.

## Independent crosschecks

The review used a different, exhaustive recursive enumeration of every multiset
representation (nondecreasing coins) rather than the canonical-prefix recurrence.

- 1,141 DP queries were checked across all 128 subsets of `{1,...,8}` containing
  1, for totals through 14 up to the first nonunique minimum in each set.
- Entire search outputs were compared with independent enumeration of every
  finite denomination subset for `(k,r,horizon)=(2,3,12),(3,5,18),(3,3,16)`.
  Both methods found respectively 0, 1, and 0 survivors.

All comparisons agreed. See `search-review-tests.json`. These checks support the
implementation review; they are finite software checks, not Lean proofs.

## Requirements for a genuine certificate

A replayable branch certificate should bind the exact source and inputs, record
every include/exclude branch, and justify each rejected edge with one of:

1. Two distinct minimum-cardinality multisets, with a complete lower-bound proof
   or a verified DP recurrence establishing their minimality.
2. The next-coin deadline.
3. Three explicit pairs at a common positive difference.
4. Explicit d,2d,a,a+d satisfying the doubled-step hypotheses.

The verifier must also prove that every possible membership branch has been
accounted for, or evaluate an equivalent finite search inside Lean and prove
its reflection theorem. `last_dead`, a node count, or a Python `exhausted` flag
does not supply that verification on its own.
