# Seven-point cores in a ten-point counterexample

Suppose a seven-point subset avoids the smaller of the two rare distances. If an eight-point subset also avoids it, the eight-core calculation applies. Otherwise each of the three remaining vertices has a spoke of this rare distance to the seven-point subset.

The enumeration uses all 36 retained four-colour seven-site roots. Across these it retains 5,600 unary spokes and 5,200 after the per-vertex rare-colour budget. Just 4,227 unordered pairs support an admissible colour for their connecting edge. The pair data form 1,272 exterior triangles. Of these only three give the necessary global counts among the 45 unordered edges. Each contains an explicit five-site impossible pattern. Original certificate 162 excludes one completion on root 5486. Certificate 131 excludes both completions on root 5502. All line numbers start at zero.

The runner verifies all 267 relevant original polynomial identities with exact multivariate integer arithmetic, including 1,441 mixed Gram minors. It also checks every reported embedding. The complete seven-core result is currently an exact computational exclusion. Its kernel assembly remains open.

Reproduce the audit with the exact original data and the packet's signed catalogue.

```sh
curl -fsSL https://raw.githubusercontent.com/alonamit1729/planar-distance-sets/c2b14bc8c617fbcb1ef8eea993b1185acc4d5642/seven-distances/certificates/level5.jsonl -o level5.jsonl
node check_seven_rooted.mjs ../../../models.tsv level5.jsonl
```
