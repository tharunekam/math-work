# A six-site prerequisite for the sharp ten-point bound

Every nine- and ten-site triangular-lattice example exhibited in this packet has exactly three rare distances. For ten points, the finite reduction now excludes every putative configuration with fewer than three rare distances, conditional on the original six-site catalogue covering all planar configurations using at most five distances. The independent numerical reduction does not require the original five-colour catalogues at orders seven, eight, nine or ten. The strengthened universal ten-site Lean theorem remains open.

## Why these are all cases

The previously checked unconditional ten-site bound gives at least five distinct lengths and at least two rare ones. In a counterexample, four frequent lengths would require 44 pairs in addition to at least one pair for each of the two rare lengths. There are 45 pairs, so exactly three lengths are frequent and exactly two are rare. The smaller rare multiplicity is at most six. Mark its edges red and let α be the maximum cardinality of a red-free subset.

There is a red vertex cover of size at most five. For at most five edges, take one endpoint of each. Six disjoint edges require twelve vertices. When two of the six edges meet, choose their common endpoint and one endpoint of every remaining edge. Thus α≥5. The calculations `EIGHT_CORE.md` and `SEVEN_CORE.md` cover α≥8 and α=7. The new calculation covers α=5 and α=6.

For α=6, use a canonical four-colour six-site subset and enumerate its four outside vertices. Every one of them has a red spoke back into the old subset. For α=5, the elementary degree and matching argument in `README.md` leaves three red graphs. A perfect matching lets one choose the independent five-set so the outside vertices are matched in sequence to its five sites. For a four-vertex path and three matching edges, take one bipartition class as the old set. The red pairs are determined by the perfect matching plus one extra edge between distinct matched pairs. There are 20 choices for this extra edge. For a triangle, three matching edges and an isolated vertex, place the isolated vertex and one triangle vertex in the old set. If their old indices are i and j, both exterior triangle vertices connect to old j, their connecting exterior edge is red, and the three other old vertices each retain their ordinary red partner. This gives another 20 choices. The checker includes all 41 templates and all outside-site permutations.

## Finite data and replay

The six-site primary file contains 1,620 patterns using at most five colours. Seven use three, 104 use four, and 1,509 use five. Applying all site permutations and normalizing colour names produces 831,805 distinct labelled words. Each tested six-site face must belong to that list. Further exclusions use 267 original four- and five-site signed polynomial identities. Their exact coefficient expansions, involving 1,441 mixed Gram determinants, are rechecked in the same run.

| Maximal red-free core | Old roots | Retained unary spokes | Spokes satisfying the rare budget | Allowed unordered spoke pairs | Completed ten-site counterexamples |
| --- | ---: | ---: | ---: | ---: | ---: |
| Five sites | 269 | 5,551 | 4,527 | 1,976 | 0 |
| Six sites | 111 | 1,073 | 790 | 502 | 0 |

Every last candidate is tested against its actual ten-site distance histogram. The calculations retain all labelled site and palette freedoms. The six-site coverage premise is recorded explicitly in the JSON receipt. The physical example at ten sites already has a separate successful kernel receipt.

Use the original raw files at the pinned source commit. The program checks the input digests. The full result contains all 380 root records. The seven- and eight-core programs and their separate receipts are also in this directory.

```sh
curl -fsSL https://raw.githubusercontent.com/alonamit1729/planar-distance-sets/c2b14bc8c617fbcb1ef8eea993b1185acc4d5642/seven-distances/certificates/L6.json -o L6.json
curl -fsSL https://raw.githubusercontent.com/alonamit1729/planar-distance-sets/c2b14bc8c617fbcb1ef8eea993b1185acc4d5642/seven-distances/certificates/level5.jsonl -o level5.jsonl
node classify_ten_from_six.mjs ../../../models.tsv L6.json level5.jsonl
```
