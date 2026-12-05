# Every extension needs six deletions and four insertions

Let \(F\) be the archived [346-point donor](../search/intermediate/horizon-4382.json). If a set \(A\) satisfies every dyadic row bound for \(64\le n\le4382\), then
\[
 |(F\setminus A)\cap[0,4382)|\ge6,\qquad
 |(A\setminus F)\cap[0,4382)|\ge4.
\]
Consequently it changes at least **ten** membership decisions below 4,382. Membership at and above 4,382 is free. These are lower bounds for this donor. An extension at distance ten has yet to be found.

## Deletions

At the seam, \(F\) contributes twenty disjoint off-diagonal pairs, counted in both orders. The ceiling is 32. At least four pairs must lose an endpoint. The [four-deletion calculation](h4382-radius-eight.md) excludes every completion with exactly four deletions, allowing any number of insertions.

Now take five deletions. Choose four lost pairs and their deleted endpoints, then choose a fifth donor point. The resulting 26,511,840 descriptions represent 24,372,288 distinct sets. The fifth point can lie outside all twenty pairs, in a fifth pair, or at the other endpoint of an already chosen pair. Those alternatives give \(77{,}520\cdot306\), \(\binom{20}{5}2^5\), and \(\binom{20}{4}4\cdot2^3\) distinct sets respectively.

For each distinct deletion set the checker computes every individually admissible insertion. A completion can include only such points, since each additional point can only increase a row count. Adding all of them provisionally still misses a floor in 24,372,204 cases. There are at most 158 candidate insertions for any deletion set. For the remaining [84 sets](../receipts/five-maximal-survivors.tsv), an exhaustive inclusion/exclusion check visited 12,473 states and found zero completions. At row 4,382, deleting five points can reduce 40 original representations by at most ten. The remaining count already exceeds the lower bound of 16, so a completion using the free point 4,382 could always discard it.

All eligible insertions for the 84 remaining sets exceed half the horizon. Their constraints are consequently linear. An [independent integer certificate](../search/five-survivor-duals.json) for each set gives a negative constant after all variable coefficients cancel. The [replay](../receipts/five-survivor-duals.log) checks all 84 without a solver.

## Insertions

Fix four of the forced seam deletions. A completion using at most three new points must recover every earlier lower bound even after all further donor deletions are provisionally undone. The previous exhaustive triple search, including subsets of padded triples, leaves 4,126 possibilities across all 77,520 choices. Each possibility uses three insertions.

For each possibility retain every donor point whose removal alone would violate an earlier floor. Such a point must occur in every completion, since further deletions can only lower a row. At most two additional donor points are individually removable. Remove *all* of them. This produces a lower bound on every representation count in every completion with those insertions. All 4,126 resulting sets exceed a ceiling. Adding the optional point 4,382 can only increase that count. Thus no completion can use three or fewer insertions, however many donor points it deletes.

The [receipt](../receipts/horizon-4382-ten-edits.json) includes the input hash, exact sources, build and run commands, and complete output.
