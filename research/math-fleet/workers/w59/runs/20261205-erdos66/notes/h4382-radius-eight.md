# Extending the 4,382 witness needs at least nine changes

Let F be the 346-point donor in [horizon-4382.json](../search/intermediate/horizon-4382.json). Every set meeting the dyadic row bounds at all integers from 64 through 4,382 deletes at least **five original points** below 4,382, even if it may insert arbitrarily many new points. Its symmetric difference with the donor has at least **nine points** below 4,382. The existence of a repair at distance nine is open.

Row 4,382 has 40 ordered representations in the donor and allows at most 32. Its twenty disjoint unordered pairs are all off the diagonal. Four distinct pairs must each lose an endpoint. Choosing four pairs and one endpoint per pair gives 77,520 possibilities.

## Four deletions with unlimited insertions

After four such deletions the seam already has 32 representations. For each deletion set, retain as candidates all individual insertions that preserve every upper bound. Any completing set must use a subset of those candidates, since adding more points can only increase representation counts. A row with slack zero forbids a new diagonal, and a row with slack below two forbids an off-diagonal pair with a retained donor point. No case leaves more than 68 candidates.

The independent bitset checker provisionally adds every candidate and tests deficient rows at that maximum. Even this superset falls below a lower bound in 77,517 cases. For each of the other three cases it partitions the remaining choices at a candidate point, recomputes lower and upper bounds, and checks both branches. No assignment survives. The donor omits zero. The optional point 4,382 can only affect the seam, and that row already meets its lower bound with equality at its upper bound before any insertion.

A second proof closes the three exceptional cases by adding integer inequalities. Their 18, 18, and 27 individually eligible insertions all exceed half the horizon. Two insertions therefore cannot sum to a tested row, so each row count is linear in their membership bits. The [three certificates](../search/three-supersets-dual.json) cancel every variable and leave the contradictions \(0\le-10\), \(0\le-10\), and \(0\le-50\).

## Eight edits

At least five of eight possible edits must now be deletions, leaving at most three insertions. After the four forced removals, the bounded checker extends every possible smaller insertion set to a triple, retaining a triple only if it can cover all earlier deficits. It then tests each subset, all additional donor deletions permitted by the edit budget, and optional membership at the seam. There are 4,126 triples meeting the earlier lower bounds and 4,129 full checks. None repairs every row.

Eight independent differential fixtures exhaust all 112,734,768 edit assignments for this second calculation. They agree on all 292,784 feasible assignments, including 192,938 that require the optional horizon point. The [receipt](../receipts/horizon-4382-radius-eight.json) binds the source hashes, input, compiler commands and complete output.
