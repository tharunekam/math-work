# Exact dependency neighborhood in Spencer’s symmetric local-lemma bound

For a fixed k-subset S of an n-point set, the bad event for T shares at least one random edge iff the intersection S∩T contains at least two vertices. The closed neighborhood includes S itself. Its exact size is

    L(n,k) = C(n,k) - C(n−k,k) - k C(n−k,k−1).

The subtracted terms count disjoint k-sets and k-sets meeting S in one vertex. In Lean the general count for intersection size j uses the disjoint pieces T∩S and T∖S, freely selected from S and its complement. For n≥k≥2, the symmetric Lovász local lemma therefore applies when 2 exp(1) L(n,k) ≤ 2^C(k,2). This is Theorem 4.5 of Igal Sason, *The Lovász local lemma: foundations and applications*, AIMS Mathematics 11 (2026), 19659–19715, https://doi.org/10.3934/math.2026798. The source transfers the resulting graph and complement to the canonical diagonal Ramsey number. The probabilistic graph construction adapts Juan Pablo Traverso Gianini’s Apache-2.0 implementation at commit 9d020fa8fb20e9426c2d6780a3cfab4a68794d89. Spencer’s published 1977 asymptotic lower bound supplies the attribution for the method.

With the conservative integral replacement 2 exp(1) < 6, the ten selected examples use this exact count. The cutoff generator computes all k from 3 through 128 and exhaustively enumerates 32,646 k-sets over 90 small (n,k) checks. It confirms both endpoints of every nonempty computed cutoff. Multiplying L(n,k) by k! gives an equivalent test in falling factorials of length at most k. The Lean source requests an independent kernel check of ten explicit canonical lower bounds. The improved closed-neighborhood count changes finite bounds additively in the examples. It supplies no larger limiting constant and no convergence proof for Erdős 77.

- Joel Spencer, “Asymptotic lower bounds for Ramsey functions”, Discrete Math. 20 (1977), 69–76. https://doi.org/10.1016/0012-365X(77)90044-9
- Juan Pablo Traverso Gianini’s formalization, https://github.com/jtraverso/lovasz-local-lemma/tree/9d020fa8fb20e9426c2d6780a3cfab4a68794d89
