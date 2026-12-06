# Simultaneous induced removal for the tetrahedron reduction

The registered H2 starts with a tetrahedron-free family of triples on `Fin n`. For each real η > 0 it asks for a δ > 0, independent of n, such that at most δ choose(n,4) induced one-edge four-sets can be eliminated with at most η choose(n,3) triple edits. The repaired graph must still be tetrahedron-free. The budget counts additions and deletions.

## Registered proof

The assembled proof uses a direct finite argument. Fix a pair of vertices and sample a list of landmark vertices. When the three known faces of a four-set force its fourth face, the first forcing landmark predicts that face. When all primary landmarks leave it undetermined, an auxiliary sample bounds the average error. Each pair query in this predictor comes from the link of a landmark. [Landmark predictor](W390Landmark.lean) · [Ordered error count](W390AnchorBlocks.lean)

Two forbidden patterns in a clean link give a bound on the size of a shattered set. The registered construction uses the bound 252. If a pivot link admits too many separated rows, Sauer–Shelah and a finite sampling argument produce an ordered witness to a forbidden four-set. Counting where such a four-set can occur bounds the number of exceptional pivots. Covers of the other links yield a single finite labeling of the vertex set and a Boolean table with small total prediction error. [Link obstruction](W390LinkVC.lean) · [Packing bound](W390PivotCount.lean) · [Bounded approximation](W390Bounded.lean)

Split the label classes into blocks with controlled sizes, then sample one representative per block. The density hypothesis bounds the proportion of representative choices containing a forbidden four-set. A separate average bounds the edit cost. One choice satisfies both conditions. Pulling its induced graph back to the full vertex set gives a uniform repair. The pullback stays clean when several vertices map to the same representative. The unordered edit count includes every addition and deletion. [Balanced refinement](W390Blocks.lean) · [Representative selection](W390Selection.lean) · [Final parameter choice](W390RemovalProof.lean)

The theorem `W390Canonical.simultaneous_induced_removal` supplies the body of `OMA.solution`. The assembler produces a single submission file importing the checked upstream reduction. The binding records the hashes of its 32 source modules. The four-column quantitative specialization has its own research modules and checker records. [Assembly](assemble.py) · [Binding](candidate-binding.json) · [Full argument](DIRECT-REMOVAL.md) · [Quantitative derivation](notes/four-column-packing.md)

### Verification history

At `9a1e13c`, the pinned Windows run passed 20 registered modules cleanly. Two modules had compile errors, one had an unused-section-variable warning, and nine depended on a failed module. Commit `f099887` repairs the reported registered diagnostics. It assembles to 194,952 bytes with SHA-256 `441493e56a4678118aa045e2190934065d6c709e6d0fc6bb8a854dab5de682d8`. A passing stock-checker receipt is required for submission. [Run receipt](receipts/47583383946/result.json) · [Worker state](../../math-fleet/workers/w390/STATE.json)

The Linux recheck of `f099887` passed 25 of the 32 registered modules cleanly. It reported one style warning in `W390PivotCount` and one typeclass mismatch in `W390Quartets`, leaving five downstream modules blocked. The same run checked the research theorem `W390Packing.approximate_link_covers_sharp`, including its four-column obstruction and explicit cubic row bound. [Linux run receipt](receipts/47569132844/result.json)

The first complete Windows stock run at `f5c0db9` passed the submission linter, then found two Lean errors in `W390Bounded` and two warnings. Its exit code was 1. The revised row-color proof now extracts the witness from `Finset.mem_filter` at the actual vertex. The scalar bound uses an explicit equality of the two reciprocal expressions. The refined error lemma omits its unused index instances. The revised 32-module assembly has SHA-256 `e2d2bf8bf849dbaef0bbb7febb850a2b3026b0fe854528ca0a7cfbc1c0d02120` and awaits a new stock verdict. [Stock receipt](receipts/47599025454/stock-verdict.json)

## Initial approaches

The first decomposition used one-sided testability of the hereditary property that every four-set contains zero, two or three triples. Double-counting the four-subsets of a uniformly sampled vertex set gives the sampling bound. The general testability theorem gives a separate mathematical route to H2. [Sampling lemmas](W390Sampling.lean) · [Testability interface](W390Tester.lean) · [Rödl and Schacht](https://www.math.uni-hamburg.de/home/schacht/abstracts/07stoc.pdf) · [Austin and Tao](https://arxiv.org/abs/0801.2179)

Another construction handles violations meeting a small exceptional vertex set. It clones a clean vertex onto the exceptional vertices. A four-set mapping onto three vertices has two faces mapping onto the full three-set. The other noninjective images contain no faces with three distinct images. This calculation also supports the representative pullback used in the registered proof. [Clone construction](W390Clone.lean) · [Pullback cleanliness](W390PullClean.lean)

W251 separately owns H1, the induced-free density estimate in the same reduction. [Exact parent](https://github.com/lefttosolve2/open-math-agents/blob/50d1510174a6288f6322bfc7b49fe8541378d6e7/reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.lean)
