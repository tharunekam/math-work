# Independent review of the balanced totalizer model

**Verdict: PASS for the exact reviewed artifact.** No unsound restriction was found in the counter, the conditional corner catalogs, the signed balances, or the rotation/transpose normalization. This is a mathematical and implementation review, not a new SAT result or a Lean certificate.

Reviewed source: `../totalizer_model.py`, SHA256 `5d5d5d155fba0349325f85f8d4775fde2aa375efe2aab1d4f892367a2278111a`.

Reviewed CNF: `/tmp/w10-180210011b6a-packing/totalizer/all-corners.cnf`, SHA256 `6de7c4089cdc8d839c9d19575a6c8c828b1d23e9072c6a387bcb948d3caf0db6`. Independent regeneration matched its 20,738 variables and 328,688 clauses exactly.

The reproducible review is `review_totalizer.py`; the machine-readable result is `totalizer-review.json`. No SAT solver was launched by this review.

## Truncated merge correctness

Interpret a child's kth unary bit as “its subtree contains at least k holes.” A child of length below 16 is untruncated and therefore contains at most its length in leaves. A child of length 16 may stand for a larger subtree, with all counts of 16 or more sharing the same all-true vector.

The forward clauses encode

\[
 A\ge i\ \land\ B\ge j\quad\Longrightarrow\quad A+B\ge i+j
\]

for output thresholds from 1 through 16. The backward clauses encode

\[
 A+B\ge i+j+1\quad\Longrightarrow\quad A\ge i+1\ \lor\ B\ge j+1.
\]

A missing child bit is treated as false only at that child's length. This is valid for a child shorter than 16 because that is its full leaf count. For a saturated child of length 16, the dangerous omitted bit would be threshold 17, which requires `i=16`; the condition `i+j+1 <= n <= 16` excludes the entire backward clause. Thus the encoding never incorrectly treats a saturated child's count beyond 16 as zero or as impossible.

More explicitly, let `a=min(A,16)` and `b=min(B,16)`. For a threshold k at most 16:

- If A+B is at least k, there are representable i and j with i+j=k, i at most a, and j at most b. The corresponding forward clause forces the kth output bit.
- If A+B is less than k, neither child is saturated. Taking i=A and j=B in a backward clause forces the `(A+B+1)`st output bit false. The explicit monotonicity clauses force every larger output bit false.

Consequently the output is exactly the unary encoding of `min(A+B,16)`. Induction over the merge tree establishes every quadrant count, cross count, and global count. Negating the sixteenth global bit therefore means at most 15 holes.

The independent check covered all 256 child-length pairs from 1 through 16 and all 378,880 monotone input/output profiles. It also evaluated 4,225 pairs of actual child counts from 0 through 64, including counts strictly beyond the truncation threshold. All passed. Nonmonotone output vectors are already forbidden explicitly by the merge clauses; child monotonicity follows inductively.

## Exact corner patterns without 289 negative clauses

For a catalog pattern S of size k, a flag implies each of its k distinct positive hole variables and negates the `(k+1)`st quadrant count bit. Those implications give both `S subset H` and `|H| <= k`; because `|S|=k`, they force `H=S`. No omitted cell can become an extra hole.

For each quadrant, the disjunction “at least four holes, or one of the 662 pattern flags” therefore has precisely the intended meaning: an unconstrained hole set of size at least four, or an exact listed hole set of size two or three. The support clause for each cell is redundant but valid. With at least four holes it is already satisfied; below four holes the selected exact pattern necessarily contains every hole.

The input catalog has 662 distinct sorted patterns, each with two or three distinct coordinates inside the 17 by 17 region. Its completeness is a separate geometric prerequisite. The previously replayed catalog certificate supplies computational support for that prerequisite; the 662 positive controls alone would not suffice.

The four quadrants and the central cross partition the board. Rotating a quadrant with at most three holes to NW is valid whenever there are at most 15 total holes. Transposition preserves NW and the whole geometry; choosing one pattern from each of its 331 pairs is a normalization of existence. No individual packing is required to be symmetric.

## Small sound strengthenings and their dependencies

Indices below are Python indices: `q[k-1]` represents a count of at least k.

| Clause or change | Mathematical meaning | Required justification |
|---|---|---|
| `[qs[q][1]]` for each q | Each quadrant has at least 2 holes | Already implied by the exact conditional catalog: every selected pattern has at least 2 holes, while the alternative gives at least 4 |
| `[qs[a][2], qs[b][2]]` for each adjacent pair | Adjacent quadrants cannot both have at most 2 holes | The source's `depth12-proof`, using its original geometric projection; with the existing at-least-2 bounds this is exactly the forbidden adjacent-two pattern |
| `[corners[11]]` | Total quadrant holes at least 12 | The source's complete quadrant-sum proof: corner minimum, adjacent-two exclusion, complete catalog, and the three A0/A2/B refutations |
| `[-cross[3]]` | At most 3 cross holes | Global hole count at most 15 plus quadrant sum at least 12 |
| `[total[14]]` | At least 15 holes, hence exactly 15 | Either the twelve-hole bound plus area modulo 5, **or the simpler subset-selection normalization below** |

The adjacency pairs are `(0,1)`, `(0,2)`, `(1,3)`, `(2,3)`. The quadrant-sum bit can be made available without adding a merge: reassociate the current tree as `north=merge(q0,q1)`, `south=merge(q2,q3)`, `corners=merge(north,south)`, and `total=merge(corners,cross)`. This has the same four merges of length-16 vectors as the current global tree, with different intermediate meanings.

### Exact-15 normalization needs no twelve-hole theorem

For an upper-bound contradiction, the existence of any packing with at least 242 tiles implies the existence of one with exactly 242 tiles: choose a 242-element subset of its tiles. Disjointness and board containment are inherited. The chosen tiles cover exactly `5*242=1210` cells, so they leave `1225-1210=15` holes. Then choose a quadrant with at most three holes, rotate it to NW, and apply the transpose normalization.

Therefore adding the fifteenth global count bit as a unit preserves existence for the full question of whether at least 242 tiles fit. This is a normalization by deleting excess tiles; it is **not** an assertion that every model currently satisfying the at-most-15 bound already has exactly 15 holes. In Lean, the additional obligations are finite subset selection, inherited disjointness/containment, and the cardinality of a disjoint union of five-cell tiles. No large prior SAT theorem is required for this particular normalization.

### Prior-certificate scope

The pinned source lists `depth12-proof` as 10,415 retained RUP steps and 2,529,055 uncompressed bytes. Its statement CNF has already been independently regenerated and matched, but the source-audit receipt does not claim that this particular proof has been replayed in this session. The twelve-hole argument additionally lists A0, A2, and B proofs with 138,536, 174,171, and 156,369 retained steps. Adding the twelve-hole unit to exploratory search is mathematically justified by the source's stated argument, but a final certified solution must either replay and connect those prerequisites or derive an alternative proof. Their hashes alone are not checker receipts.

The current review does not change any source, start another solver, or establish the full n=35 exclusion.
