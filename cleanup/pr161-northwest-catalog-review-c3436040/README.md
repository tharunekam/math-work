# Independent review of the northwest-catalog helpers

This review concerns [math-work PR #161](https://github.com/tharunekam/math-work/pull/161), frozen at `c3436040ca519a107fef839bda2f3f3a09ec1f87`. The existing coordinator retains the proof branch and publication responsibility. The independent reviewers found no defect in the helper claims made by that exact source. The hosted compiler run was still in progress at the stated observation time; this checkpoint records no terminal verdict.

## Physical geometry and saved rows

Enumeration of all four legal V orientations gives 1,152 distinct five-cell tiles meeting the 17 by 17 northwest region: 900 lie wholly inside and 252 cross its boundary. Projection preserves all five cells of each selected tile. Conflict predicates therefore account for collisions outside the region as well as inside it.

All 2,017 literal counter rows match an independently generated 289-input, at-most-three counter, in the same order, sign and variable IDs. The source extractor selects one-based DIMACS rows 53,841 through 55,857 correctly. Its first row is `[-1153,1442]`; its last is `[-1441,-2305]`. The extension theorem retains its explicit at-most-three-hole and assignment-agreement hypotheses.

The reviewers also checked all 658 distinct triple patterns and their 658 transpose selectors: the table consists of 329 true transpose pairs. The omitted original catalog indices are 26, 27, 230 and 231. Triple blockers assume three actual holes and exclusion from every listed triple; the two-hole blockers use the different cardinality.

## Generic positive-RUP soundness

Every premise used in a propagation step must have a strictly smaller clause index. Unit propagation marks the opposite of the remaining literal, and an empty filtered clause closes the contradiction. The wrapper requires a successful nonempty scan and a literal empty final clause. It concludes `Impossible db m` for the exact input-prefix clause function.

The generic checker allows natural-number variables and total trie lookup and stops processing hints once conflict is reached. Those choices preserve the generic theorem. The concrete generator separately verifies literal bounds, live earlier positive premise IDs, field widths and absence of trailing conflict hints. Establishing the decoded database and physical input identities remains essential. Neither generic RUP module depends on the canonical admitted `main`.

## Input and compiler evidence

The independent input review recomputed SHA-256 and Git blob IDs for all 18 Lean modules, totaling 197,783 bytes. The request, frozen statement and dependency manifest match. Its audit has exactly one `#check` and `#print axioms` pair for each of 173 distinct declarations, in order: 58 new declarations and 115 dependencies.

[Run 47402853204](https://github.com/tharunekam/math-work/actions/runs/47402853204/job/145285582963) entered its combined runtime-preparation, compilation and audit step at 18:55:40 UTC. At 18:58:51 UTC, no terminal artifact was available. Success requires all 18 modules, all 173 permitted-axiom reports and unchanged pinned inputs. A partial diagnostic audit would not establish whole-request success.

## Remaining mathematical connection

One physical hole assignment must link the row-major northwest bits to the corner used for the budget and satisfy every concrete incidence, counter and blocker row. The full concrete RUP trace must then check to the empty clause. These conditions are not supplied by this request. The all-board case split and the original A214294 statement remain further work. This review is a conditional-helper review and casts no community approval vote.

[Exact source packet](https://github.com/tharunekam/math-work/tree/c3436040ca519a107fef839bda2f3f3a09ec1f87/verification/math-fleet/20261204T1828Z-catalog-53e3f53c6189/hosted-lean-catalog-semantics-v1) · [Machine-readable evidence](audit.json)
