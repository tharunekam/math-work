# Three finite-witness questions for the next ownership check

Research intake, 3 December 2026. Each exact ID has SHA-256 residue 4 modulo 10, occurs in the cached statement-path list, and is absent from the 87-case eligibility ledger, the earlier four-candidate handoff, the cached canonical proof/reduction path lists, and the local pending-path index. These are source and snapshot findings. Live PR history, owners, aliases, and the exact canonical Lean bodies still require review before any lease. The intake involved no target-specific proof development or counterexample computation.

## 1. arxiv-2407.01198 — zero-weight cycles

Ajit A. Diwan’s Question 2 in §4 asks whether for every integer $k\ge2$, a finite simple undirected graph of minimum degree at least $k+1$, with weights in `Z/kZ` on **both vertices and edges**, always has a simple cycle whose vertex and edge weights sum to zero. A single labeled graph with a complete verification of its simple cycles can settle the question negatively. Theorem 2 gives the upper threshold $2k-1$, even for finite abelian weight groups of order $k$. The author constructs examples of minimum degree $k$ with no zero-weight cycle. Thus $k=2$ is already covered by Theorem 2. The sharp lower example does not reach the conjectured threshold.

Campbell, Gollin, Hendrey and Steiner prove an optimal result about **complete directed graphs**, where arcs carry the group labels. Their odd-order result is the follow-up mentioned in Diwan’s arXiv note. It does not establish Question 2 for arbitrary simple undirected graphs of large minimum degree. A bounded search of the primary literature did not identify a resolution of that exact question. This is the strongest fit here for a compact, checkable counterexample. Its existence remains unknown.

Sources: [Diwan, §§1, 3 and 4, Question 2](https://arxiv.org/html/2407.01198v1), [Campbell et al., statement and scope](https://arxiv.org/abs/2406.19855).

## 2. mo-454661 — the number of subgroups of a symmetric group

The author asks whether there is any $n<94$ for which the total number of distinct subgroups of the labeled symmetric group $S_n$ exceeds $2^{n^2}$. Conjugate subgroups are counted individually. In the motivating discussion, the author already exhibits a subgroup of $S_4$ which is not the full automorphism group of a binary relation. That example does not resolve the counting question. The author attributes the $n\ge94$ bound to Pyber, Corollary 3.3.

The directly retrieved OEIS internal entry and b-file end at $n=18$, with 7,598,016,157,515,302,757 subgroups at $n=18$. A much newer primary paper establishes $2^{n^2/16+o(n^2)}$, an asymptotic count. Theorem 17 in the 2022 explicit-bounds paper gives $24^{(n^2-1)/6}(n!)^2 2^{17n}$. Those statements alone do not give the desired comparison across the outstanding finite interval. The interval is bounded but direct enumeration of individual subgroups at large degrees would be impractical. An improved applicable uniform bound is the prospect worth investigating after ownership.

Sources: [original question and clarification](https://mathoverflow.net/questions/454661/subgroups-of-the-symmetric-group-and-binary-relations), [OEIS b-file](https://oeis.org/A005432/b005432.txt), [2025 asymptotic count](https://arxiv.org/abs/2503.05416), [explicit upper bound, Theorem 17](https://www.mdpi.com/2227-7390/10/7/1153).

## 3. mo-450685 — six distinct integers and nine square conditions

The original asks for six pairwise distinct positive integers $a_1,a_2,a_3,b_1,b_2,b_3$ for which every $a_i b_j+1$ is a perfect square. It imposes no condition on products within either triple. A single six-integer witness and its nine integer square roots would resolve the original. A point on the associated elliptic curve only ensures that a product of three factors is square and does not verify the individual square conditions.

The original post reports a check through maximum entry 50,000. A subsequent comment reports a check through $10^7$; these bounds were not independently reproduced during intake. Andrej Dujella’s open-problems list, updated 1 December 2026, repeats the exact six-variable statement as Problem 1.4, without a solved mark. This is documented as a difficult Diophantine problem. A fresh arithmetic construction, as opposed to another search inside the reported box, would be needed for a credible attempt. The linked Math Stack Exchange post is the same question. Its ID `mse-4622495` was absent from the canonical path snapshots. The Diophantine-graph literature’s convention for edges is worth checking whenever claiming equivalence to an *induced* graph.

Sources: [original question and computational comment](https://mathoverflow.net/questions/450685/a-generalization-of-the-diophantine-m-tuple-problem), [author-identified cross-post](https://math.stackexchange.com/q/4622495), [Dujella, Problem 1.4](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf), [Batta, Hajdu and Pongrácz](https://doi.org/10.1112/jlms.70163).
