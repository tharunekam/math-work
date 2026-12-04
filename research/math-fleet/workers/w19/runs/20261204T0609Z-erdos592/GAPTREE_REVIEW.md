# Independent review: finite gap geometry

Reviewed source: `lean-verifier/scratch-modules/W19GapTree.lean`, SHA256 `9f6b5ace7146ae54d718171117bd30d40e5d4f4c505c5d34acd63d1db18b20c1`.

The checked source matches its receipt and audit summary. The source build has empty output and exit zero; all fifteen printed declarations use only standard Lean axioms. The module establishes the requested finite gap-to-nested-partition construction, with no claim about adaptive games or the canonical Ramsey theorem.

## Statement and proof assessment

At level h, `levelCuts g h i` is exactly the finite set of gaps before leaf i that still have height greater than h. Its cardinality is a monotone block number. For ordered leaves i≤j, the two cut sets are nested; equality of their cardinalities therefore forces equality of the sets. This justifies the central equivalence: the block numbers agree exactly when every gap from i through j−1 is at most h.

`gapInterval` uses those same inclusive-left/exclusive-right indices. The finite supremum is zero on an empty interval, and `intervalMax_le_iff` correctly translates the supremum bound into the pointwise gap condition. Thus `levelCode_eq_iff_intervalMax` gives the first merge level exactly, including the diagonal i=j. `adjacent_intervalMax` checks the sensitive off-by-one case: the interval from `a.castSucc` to `a.succ` is the singleton gap `{a}` and has height `g a`.

The family of partitions is correctly nested in h: equality at a lower level implies equality at a higher level. The proof handles either ordering of the leaves. Each block is convex because its code is monotone. Positive prescribed gap heights make the level-zero code strictly increasing, hence give singleton bottom blocks. A common upper bound K makes every top code zero, hence gives a single root block. The empty-gap case n=0 remains valid and has one leaf.

No defect was found in these proofs or assumptions.

## Application boundaries

`intervalMax g i j` is an oriented interval function. For i>j its interval is empty and its value is zero; it is not a symmetric distance on arbitrary ordered pairs. The main equivalence explicitly assumes i≤j. A future LCA-distance wrapper must sort the endpoints or use the corresponding reversed interval.

The module constructs nested convex equivalence relations, with exact bottom, top, and adjacent-height facts. It does not yet package their quotient blocks as the recursive tree/script datatype used by the Architect–Builder games, nor prove that labels can be assigned while respecting those games' causal turns. Those are distinct remaining interpretation steps. Likewise, the result does not infer that arbitrary separately prescribed pair profiles have one compatible shared event sequence.

For the current finite geometry assignment the verified nested-partition representation is sufficient and precise. It supplies the missing realizability fact for a chosen consistent positive bounded gap sequence, while leaving schedule compatibility as a separate obligation.
