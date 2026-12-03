## Result

This batch gives an affirmative answer to the hereditary graph-counting question in [MathOverflow 20135](https://mathoverflow.net/questions/20135/counting-graphs-whose-vertex-induced-subgraphs-are-members-of-a-fixed-set), for g(n) = n log n.

The witness class A consists of finite simple graphs in which every vertex subset S spans at most 2|S| edges. The proof establishes:

* A is hereditary under every injective relabeling/induced subgraph.
* The labeled speed of A is eventually at most n^(6n).
* With c=1 and the source's strict inverse cutoff, the local closure eventually contains at least n^(tn) labeled graphs for every natural t.

The statement expresses the cutoff as (m/c) log(m/c) < n, which is equivalent to the source's positive inverse cutoff for positive n. The proof counts fixed-density labeled edge sets, bounds all small dense vertex subsets uniformly, and then derives the required asymptotics. All helper lemmas are in the proof file.

## Files and verification

* Prerequisite: `statements/mo-20135.lean`.
* Complete proof: `proofs/mo-20135.lean`.
* Both files passed the unchanged official linter and checker in [run 47066022013](https://github.com/tharunekam/math-work/actions/runs/47066022013).
* The exact original checked head is `ebea24dbf48917464afa43218bba1e78d5c9ae83`, based on upstream `f9bb78b92c4f2e6d546ec9475d62a92d1e950f75`.
* The exact root-qualified statement guard passed. The solution's axioms are only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` dependency.
* Independent review of the source translation and final proof passed. The official statement verdict still requests human review of the translation.
* [Preserved raw receipts and complete log](https://github.com/tharunekam/math-work/tree/5f7b1c081799833ef572e09afc2f9037f07cf625/research/math-fleet/workers/w06/runs/20261203T0700Z-new-root/mo-20135/receipts).

## Scope and attribution

This addresses the question itself, including the requested hereditary condition. Earlier PR #164315 describes only the introductory girth equivalence and expressly leaves the counting question unstated. The publisher must resolve that earlier reservation before opening this batch.

The local-sparsity technique is published, notably Proposition 1 of Michael Krivelevich's [Finding and using expanders in locally sparse graphs](https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf). This submission contributes the complete precise answer and Lean formalization. It does not claim historical mathematical priority or a cash prize.
