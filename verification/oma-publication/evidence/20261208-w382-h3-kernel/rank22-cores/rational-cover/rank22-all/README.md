# Integer certificates for the Erdős 142 rank-22 endpoint

For each four-term-progression-free 22-element subset of positions 0 through 44, the desired conclusion is that any progression-free extension to positions 0 through 89 selects at most 18 points in positions 45 through 89.

An affine image of a consecutive interval of length (n) retains four-term-progression-freeness. Every row therefore has a known integer upper bound through length 29. At a case-split leaf, already selected points spend some of the row budget, and a point which completes a four-term progression has zero available capacity. Nonnegative integer multiples of the rows cover every other right point to weight 1,000. An integer ceiling of 18 closes the leaf. Each internal node covers both Boolean values of one right position.

The checked class with left prefix 161 is already in the adjacent `rank22-prefix161` directory. A systematic trial using every 1,423rd word starting at one-based index 355 certified all 187 sampled words, using 239 nodes and 5,260 inequalities. The trial's largest tree had 11 nodes and depth 3.

The full enumeration has 265,779 distinct left words. The eight disjoint parts in `plan.json` partition every nonempty eight-bit prefix and balance the number of exact left words. Each `prove` invocation writes the actual integer certificate trees and per-prefix statistics. The independent `replay` invocation reads the compressed trees, enumerates its own complete left class, and validates every integer row and internal alternative without invoking the search for weights. Each artifact reports explicit unresolved words if a search or a verification fails.

```sh
node generate-and-verify.cjs 0 prove receipts
node generate-and-verify.cjs 0 replay receipts
```
