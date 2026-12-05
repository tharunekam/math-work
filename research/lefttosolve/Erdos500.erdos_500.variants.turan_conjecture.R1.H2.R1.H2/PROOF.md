# Simultaneous induced removal for the tetrahedron reduction

The registered H2 starts with a tetrahedron-free family of triples on `Fin n`. For each real η > 0 it asks for a δ > 0, independent of n, such that at most δ choose(n,4) induced one-edge four-sets can be eliminated with at most η choose(n,3) triple edits. The repaired graph must still be tetrahedron-free. The budget counts additions and deletions.

Let P be the hereditary property that every four-set contains zero, two or three triples. The route through one-sided testability of hereditary hypergraph properties has three obligations.

1. Identify failures of P in an induced sample. On the input graph a sample fails precisely when it contains a one-edge four-set. For a uniformly sampled t-set, double-count its four-subsets to bound its failure probability by choose(t,4) times the bad four-set density.
2. Establish the removal implication for P. Given η, find t and a positive failure threshold such that a 3-graph η-far from P fails a uniform t-vertex test with probability above that threshold. The testability theorem of Rödl–Schacht and Austin–Tao supplies the mathematical result. Its Lean proof is the main open obligation. An ordinary deletion lemma for uncolored hypergraphs does not by itself give a recoloring satisfying both forbidden induced patterns. [Rödl–Schacht](https://www.math.uni-hamburg.de/home/schacht/abstracts/07stoc.pdf) · [Austin–Tao](https://arxiv.org/abs/0801.2179)
3. Choose δ from the failure threshold and choose(t,4), enforce n ≥ t, and translate the symmetric difference back to the two finset differences in the registered conclusion. Track strict inequalities at the boundary by reserving a factor of two in δ.

A second route covers the special case in which all remaining violations meet a small exceptional vertex set. Clone a clean vertex onto those exceptional vertices. A four-set mapping onto three vertices has two distinct triples mapping onto the full three-set. The other noninjective images contain no triples with three distinct images. This supplies a concrete edit construction and isolates the remaining general repair problem.

The initial source contains elementary local lemmas. The checker receipts will identify which source versions compile. W251 separately owns the induced-free density statement H1. [Exact parent](https://github.com/lefttosolve2/open-math-agents/blob/02554452c026a5260138a37543de67b8a1b8b1ab/reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.lean)
