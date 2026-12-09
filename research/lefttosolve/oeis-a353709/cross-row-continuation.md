# A353709. High-row competition and the fixed-delay obstruction

These handwritten deductions concern the actual greedy priority and the verified cubic growth bound. They exclude two concrete scheduling models. Variable service orders with bounded outstanding counts remain unresolved, as does the original conjecture.

## The five-row construction for the 14-slot word cannot use numerical high rows

Use precisely the row assignments in the last section of `global-ideal-review.md`, with distinct nonnegative high row numbers. It suffices to suppose the assignment holds for all sufficiently late periods. At slot 8 of period `k`, row `C_(k−2)` receives residue 4. It has used residues 0, 2 and 4. Three steps later slot 11 selects residue 6 on row `C_(k−3)`. Its preceding low residues are 0 and 1. The residue-6 ticket of `C_(k−2)` is still unused and its high support avoids both intervening high masks by the distance-two rule. It was unavailable before that row's neutral birth by the submask lemma. It is therefore an actual numerical competitor. Comparing the two candidates with the identical residue 6 gives

    C_(k−3) < C_(k−2).

In period `i+1`, slots 4 and 6 use rows `C_i` and `C_(i+1)`, so these rows are also bit-disjoint. Distinct increasing positive integers with disjoint supports have strictly increasing highest set-bit positions. Thus the assigned `C_i` grow at least exponentially in `i`, whereas their indices grow linearly. This contradicts the cubic bound. This exclusion applies to that specific assignment of the 14-slot word; an alternative row assignment would require its own argument.

## A necessary overlap frequency for a pure three-phase tail

Suppose two distinguished bits have an eventual cycle `0,A,B`, where the letters denote the projected masks and A and B each carry just their named bit. In neutral period `n`, write `x_n,y_n,z_n` for the high masks after clearing both distinguished bits at the three successive positions. The neutral masks `x_n` are distinct. By heredity, each `z_n` has a previous neutral birth. Finitely many exceptions may have been born before this tail. They can be discarded since the B masks are also distinct.

Whenever `x_n` and `x_(n+1)` are disjoint, the future neutral value `x_(n+1)` was an unused candidate at the B step of period `n`. It avoids the preceding `y_n` by its eligibility one step later, and avoids `x_n` by hypothesis. Thus `z_n < x_(n+1)`. The two masks are disjoint by adjacency.

Draw this arrow from the row born as `z_n` to the row born as `x_(n+1)`. Every vertex has at most one incoming and one outgoing arrow. Arrows point forward in birth time and increase the highest occupied bit strictly. Among the first `N` periods the verified cubic bound limits each path to `O(log(N+2))` vertices. Apart from a fixed initial boundary, a missing incoming arrow requires `x_n` and `x_(n+1)` to overlap. Consequently at least `Ω(N/log(N+2))` successive pairs of neutral rows must overlap. In particular, if either color has only one outstanding ticket at each late period end, that ticket must be the most recent neutral row `x_n` because neither color may use `x_n` at either position just after its birth. Its next service then equals `x_n`, which forces `x_n` disjoint from `x_(n+1)` every time, a contradiction.

## No eventual pair of constant service delays

In the same pure cycle, assume there are positive constants `a,b` with

    y_n = x_(n−a),     z_n = x_(n−b)

for every sufficiently late period. Necessarily `a ≠ b`, since the A and B positions are adjacent and a given nonzero high mask cannot occupy both. Consecutive triples of selected numbers imply that two high masks at each of the following absolute differences of neutral indices are disjoint:

    a, b, |a−b|, a+1, b+1.

For example, the last two distances follow by comparing the next neutral position with the A and B positions of the current period. These distance constraints apply to all sufficiently late neutral indices.

Let `H=2^k` be arbitrarily large, above both distinguished bits and all pre-tail terms, and let `i` be the first neutral index with `x_i ≥ H`. All earlier terms, including colored terms, are below `H`, by heredity of their neutral bases. As the unused pure power `H` is eligible, `x_i=H`. Injectivity guarantees these thresholds exist. Look at this same high mask at each of its three occurrences, in periods `i, i+a, i+b`. In every case the term three steps earlier belongs to the same low phase and has high mask `x_(i−1)<H`. For each nondistinguished bit below `k`, the previous triple at that occurrence must cover the bit: otherwise appending it to the term three steps earlier gives a competitor below `H` by `lag_three_missing_bit`. All three predecessor masks are pairwise disjoint.

The following table uses neutral-index offsets from `i`. Each letter denotes the high mask of the indicated row restricted to bits below `k`. All three pairs partition the same set, the nondistinguished bits below `k` outside `x_(i−1)`.

| Occurrence of high mask H | Two immediate predecessors' high rows |
|---|---|
| Neutral phase in period `i` | `P=x_(i−1−a)`, `Q=x_(i−1−b)` |
| A phase in period `i+a` | `R=x_(i+a−1−b)`, `S=x_(i+a)` |
| B phase in period `i+b` | `T=x_(i+b)`, `U=x_(i+b−a)` |

The fixed-delay disjointness constraints give `P∩U=∅` at index distance `b+1`, `Q∩R=∅` at distance `a`, and `S∩T=∅` at distance `|a−b|`. Since the pairs `(P,Q), (R,S), (T,U)` partition the same set, these disjointness relations give `P ⊆ T ⊆ R ⊆ P`. In particular,

    x_(i+b) mod H = x_(i−1−a).

The right-hand side is below `H`, as its neutral index precedes `i`. The full rows have distinct neutral indices and therefore distinct integer values, forcing `x_(i+b) ≥ H`. The neutral and B terms of period `i+b` are disjoint, and that B term has high mask `x_i=H`. Thus `x_(i+b)` lacks the `H` bit and must be at least `2H`.

Writing `I(k)` for the first neutral period hitting `2^k`, this proves `I(k+1) ≤ I(k)+b` at every sufficiently large `k`. Iteration would put `2^k` at actual sequence indices `3I(k)+O(1)=O(k)`, contrary to cubic growth. Thus even an arbitrarily large pair of fixed service delays is impossible.

## The remaining matching problem

Uniformly bounded outstanding row counts do not give fixed delays. There is a precise averaged bound: summing the number of outstanding tickets over period ends counts the truncated waiting times for all tickets. For phase debt at most `D` and `N` periods this sum is at most `DN`. For any fixed `L`, at most `DN/L+O(L)` rows born in this interval can have a service delay of at least `L`. This still allows all sparse power crossings to be exceptional. With variable matching, the three previous same-phase high rows at the three uses of `H` need not coincide. The three blocker pairs then need not partition a common complement, and the inclusion argument above no longer applies.
