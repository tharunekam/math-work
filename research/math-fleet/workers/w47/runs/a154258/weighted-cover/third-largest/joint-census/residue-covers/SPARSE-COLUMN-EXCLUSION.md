# Sparse residue columns on the complete grid

Fix a set of uncovered rows at a search node. If a column has largest residue class of size h, every choice for that column covers at most h of those rows. Deleting the column and permitting h further arbitrary rows to be covered is therefore an enlargement of the feasible set, independently of every other column. Repeat the replacement when h is at most eight. An exhaustive negative answer to this enlarged problem rules out the original covering.

For any vector of positive integer row weights, the total achievable weight is bounded above by the sum of the largest class weight in each retained column plus the weights of the greatest w rows for the current unrestricted budget w. If that sum is below the total row weight, the subtree is impossible. For any fixed column value we may also replace just that column's maximum by its fixed weight, and discard values when the corresponding upper bound is insufficient. Eight rounds use different integer weights. The search then branches on every class of a selected column. All surviving singleton choices can be enlarged to the choice of one arbitrary additional row. Columns are ranked by peak assigned weight divided by the logarithm of the number of branches. This ranking and the choice of weights affect only search order; every negative pruning step is an integer inequality or a proven enlargement.

The matrix is reconstructed from the 204 certified primitive-period group partitions by `verify-conductor-partitions.py`. Its `--cover-checker` argument accepts the executable `sparse-column-cover.mjs`. The original exact C++ checker can also replay the same matrices, with a different search order. An affirmative answer of the sparse checker records only feasibility of an enlargement. The negative receipts use complete, distinct Fibonacci shifts with 2 ≤ s ≤ 214 and 2 ≤ t ≤ 108. They complement the existing 128 sectors in `weight10-expanded-checkpoint.json`. One thousand five hundred small random discrete matrices were also directly enumerated to compare every returned exclusion. The counter named `injective` includes all sparse-column replacements at the threshold eight.

Example:

```sh
python verify-conductor-partitions.py weight10-residue-partitions.json /tmp/weight9-verify-pairs --covers weight10-basis-covers.json --cover-checker "$PWD/sparse-column-cover.mjs"
```
