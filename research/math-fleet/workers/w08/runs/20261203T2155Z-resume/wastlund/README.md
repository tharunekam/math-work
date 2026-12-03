# Zero-free disk for exponential bipartite matching

The target is Johan Wästlund's Conjecture 11. For independent exponential edge costs of mean one on the complete bipartite graph with parts of sizes \(m,n\), let \(C\) be the minimum cost of a matching of size \(1\le k\le m,n\). The conjecture says that \(\mathbb E\exp(t C)\ne0\) for all complex \(t\) satisfying \(|t|<mn/k\). This folder contains research and source checks. The all-size statement has no completed proof here.

The pinned Lean statement is in `statement.lean`. The two embeddings enumerate matched row and column endpoints, and the density in its integral is the product of independent exponential densities. Its exact Git blob is `6979e5347712064105573b3ba33bb22e64e97e77`.

A finite death-process representation and an equivalent matrix spectral-radius problem are derived in `queue/derivation.md`. The reproducible rational check and its output are in the same directory.

Wästlund's Theorem 8 gives the transform recurrence. Proposition 9 describes its numerator and denominator degrees. Section 4.3 proves the zero-free disk through matching size three. The original paper and current arXiv record are the primary references. [Paper](https://arxiv.org/pdf/2602.07563) · [arXiv record](https://arxiv.org/abs/2602.07563)

An additional AI-generated manuscript claims a result for matching size four. Its webpage lists human review as open. [Manuscript](https://ideosphere.ai/papers/wastlund-zerofree)

On 3 December 2026, canonical Git commit 43f90123af851fab6e27c0ac3475d2caaae1dcb5 had the target statement, with the exact proof path absent. The relevant two GitHub PR heads added one reduction and one statement respectively. The desk, exact path queue and Palomar results from this check are in `evidence/`. [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/172896) · [Statement PR](https://github.com/lefttosolve2/open-math-agents/pull/85551)
