# The restricted tetrahedron bound

The registered step asks for an upper bound on a family of triples of `Fin n`. It assumes that every four vertices contain at most three triples and never contain exactly one. Given any positive real ε, the conclusion must hold for every such family and all sufficiently large n. The cutoff may depend on ε. [Canonical definition at the observed upstream revision](https://github.com/lefttosolve2/open-math-agents/blob/f97ead2fcafe1e6643ad7760676cbe567e7fb1a4/reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.lean)

Alexander Razborov proved the corresponding mathematical theorem in 2010. A complement within the $\binom n3$ triples sends an induced four-vertex edge count $j$ to $4-j$. The complement therefore avoids zero and three edges on four vertices. A lower density bound of $4/9$ for that complement gives the registered upper density $5/9$. The unrestricted tetrahedron conjecture remains a separate target. [Razborov, Theorem 1](https://doi.org/10.1137/090747476)

## Formal obligations

1. Prove the complement and four-vertex counting identities for the exact upstream finsets. Verify that absence of the complete four-vertex hypergraph has the same meaning as the upper bound on each induced edge count.
2. Define the finite sampling probabilities with labeled vertices and injective maps. Track the discrepancy between independent extensions of the same labeled set and extensions with disjoint new vertices. The estimate must be uniform in the input graph.
3. Reconstruct the six-vertex admissible patterns and flag coefficients used in Section 3. The certificate must cover every admissible pattern. Confirm the rational quadratic forms are positive semidefinite, and check every remaining rational coefficient with kernel-verifiable arithmetic.
4. Average the finite certificate and control the sampling error. Obtain the complement lower bound for arbitrary positive ε, uniformly for all sufficiently large n, and return it to the upstream finset statement. [Certificate in Section 3, especially equations (7)–(8) and Table 3](https://people.cs.uchicago.edu/~razborov/files/turan.pdf)
5. Compile the final file importing the registered parent, then run the upstream linter, statement check, and axiom audit on that same source. The receipt must identify the exact Lean, Mathlib, parent and source revisions.

The existing tetrahedron Lean project proves a different numerical bound for general tetrahedron-free hypergraphs. Its public finite-sampling code may inform the port. Acceptance of this step requires checking the restricted certificate against this repository’s pinned toolchain. [Existing Lean project](https://github.com/taeyool/tetrahedron-turan)

The worker claim and priority evidence cover this registered child. The site lists 12 points for the child and assigns the $500 prize to the main problem. The all-author batch review covered 6,259 initial PRs and subsequent changed revisions. [Selection evidence](https://github.com/tharunekam/math-work/blob/a31c3372792144220ae0bac0e4868391e1467a7e/research/math-fleet/workers/w251/evidence/selection.json)

## Verified scope

The 21-module formal proof discharges obligations 1–4. Its final statement agrees with the parent’s `H1` after whitespace and namespace qualification. The standalone file passed the upstream linter. The stock verifier for that file is tracked in the worker state. [Kernel receipt](receipts/full-kernel-certificate.json) · [Standalone binding](receipts/standalone-source-binding.json)

The parent uses three hypotheses. This proof supplies the restricted density bound, H1. H2 asks for induced removal with a bound on the number of triple edits. H3 asks for the density bound when a positive fraction of four-sets contain exactly one edge. Both siblings were open in the registry on December 5 at 14:50 UTC. The outer reduction’s lower density bound already has a canonical proof. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.lean)
