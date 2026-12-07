# Equality cases at order seventeen with pair codegree fourteen

Each row fixes a canonical fifteen-vertex ordinary family, its outsider z relative to the ordered marked roots, and the set D of old vertices whose z-spoke occurs in both root links. The complete ordinary top rosters are 280 E274 and 8 E275 families. The rows exhaust every possible E399 extension, up to the choice of ordinary representative. Each directed colouring is counted once for its actual z and D on that fixed representative. The totals here retain automorphisms of the old family and interchange of the two roots; they count labelled attachments, not pair-marked graph isomorphism classes.

Write B for the set of missing old pairs at both root links, q for old family edges, and α for independence of the old z-link L. Counting gives 399=119+q+|D|−|B|. Every edge of L[D] is a missing pair, since both spokes at its endpoints have both colours. Every vertex cover of L[D] leaves an independent subset of D, so α≥|D|−τ(L[D])≥|D|−e(L[D])≥|D|−|B|. The 399 upper proof gives q+α≤280. These inequalities are all tight. Therefore B=E(L[D]) and every two edges in L[D] are disjoint: two intersecting edges would be covered by one vertex, contradicting τ=e. This argument works at arbitrary orders.

The ordinary-marked cap F(15,8)=269 from W67 packet `computations/prescribed-sixteen/single-centre-caps` (native receipt 96465c672abc21a2de059a2d27dee257bfde2704) eliminates α=8,9 at q≥271; α≥10 is ruled out by q+choose(α,2)≤311. Lower α cases leave only (q,α)=(274,6),(275,5), using the full old-centre census in the primary M(17,14)=399 packet 6c55da581691e502cc60f85dc6a34904feb3d36c.

| q | Missing pairs | Candidate flags | Feasible flags | Labelled expansions |
|---|---:|---:|---:|---:|
| 274 | 0 | 248 | 146 | 36,644 |
| 275 | 0 | 465 | 345 | 533,508 |
| 275 | 1 | 390 | 300 | 600 |

The E274 positives use 92 distinct old ordinary types. E275 positives cover every one of its 120 old centres and every type. All 312 infeasible flags have an independent unsatisfiability proof from three search nodes each after binary parity substitution. Each positive row retains one colour/omission string, checked directly against all 2,380 physical four-subsets. In total 570,752 expansions are counted from the fixed labelled ordinary representatives.

Run `node census.js /path/to/math-work`. The first procedure branches directly on ordinary-pair colours and verifies positive families. The second independently recognizes forced opposite signs via a bipartite component computation, simplifies the remaining clauses and computes the exact number of assignments, including all unused Boolean variables. TSV columns are ordinary index, outsider, D bitmask, number of missing pairs, exact model count, count-solver nodes, first-solver nodes and first colour witness. Colours 0 and 1 name the two root choices, D uses both and X uses neither. Ordinary triples and pairs use lexicographic vertex indices. Exact colours are witnesses; the subsequent isomorphism quotient is a separate question.
