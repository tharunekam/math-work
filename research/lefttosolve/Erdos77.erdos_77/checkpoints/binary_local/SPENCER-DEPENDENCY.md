# Exact dependency neighborhood in Spencer’s symmetric local-lemma bound

For a fixed k-subset S of an n-point set, the bad event for T shares at least one random edge iff the intersection S∩T contains at least two vertices. The closed neighborhood includes S itself. Its exact size is

    L(n,k) = C(n,k) - C(n−k,k) - k C(n−k,k−1).

The subtracted terms count disjoint k-sets and k-sets meeting S in one vertex. In Lean the general count for intersection size j uses the disjoint pieces T∩S and T∖S, freely selected from S and its complement. For n≥k≥2, the symmetric Lovász local lemma therefore applies when 2 exp(1) L(n,k) ≤ 2^C(k,2). This is Theorem 4.5 of Igal Sason, *The Lovász local lemma: foundations and applications*, AIMS Mathematics 11 (2026), 19659–19715, https://doi.org/10.3934/math.2026798. The source transfers the resulting graph and complement to the canonical diagonal Ramsey number. The probabilistic graph construction adapts Juan Pablo Traverso Gianini’s Apache-2.0 implementation at commit 9d020fa8fb20e9426c2d6780a3cfab4a68794d89. Spencer’s published 1977 asymptotic lower bound supplies the attribution for the method.

With the conservative integral replacement 2 exp(1) < 6, the ten selected examples use this exact count. The cutoff generator computes all k from 3 through 128 and exhaustively enumerates 32,646 k-sets over 90 small (n,k) checks. It confirms both endpoints of every nonempty computed cutoff. Multiplying L(n,k) by k! gives an equivalent test in falling factorials of length at most k. The Lean source requests an independent kernel check of ten explicit canonical lower bounds. The improved closed-neighborhood count changes finite bounds additively in the examples. It supplies no larger limiting constant and no convergence proof for Erdős 77.

- Joel Spencer, “Asymptotic lower bounds for Ramsey functions”, Discrete Math. 20 (1977), 69–76. https://doi.org/10.1016/0012-365X(77)90044-9
- Juan Pablo Traverso Gianini’s formalization, https://github.com/jtraverso/lovasz-local-lemma/tree/9d020fa8fb20e9426c2d6780a3cfab4a68794d89

## How much can the exact count improve the cutoff?

Sason reported numerical evidence after equation (4.12) that the fractional improvement tends to zero. There is a uniform additive bound. Write P(n,k) = C(k,2) C(n−2,k−2). Counting just the sets that meet a given k-set in precisely two vertices and then charging every shared pair gives

    P(n−(k−2),k) ≤ L(n,k) ≤ P(n,k).

Consequently any value n passing the exact test can beat the coarse cutoff by at most k−2 vertices. For k≥32 the coarse test already passes at k². Combining these two facts proves that the fractional improvement is at most 1/k, including for the published real multiplier 2 exp(1). The source `ErdosSpencerExactGap.lean` formulates these as finite, integer comparisons without a maximum or asymptotic regularity assumption. A separate integer replay checks the sandwich at 2,394 finite parameters. At k=128 the cutoff difference with multiplier 6 is 84; the upper bound is 126. This controls this one local-lemma refinement specifically.

For k≥32, even the relaxed requirement L(n,k)≤2^C(k,2) implies the explicit method ceiling exp(1) n ≤ k (√2)^(k+1). Let t=k−2 and A=max(n−k+1−t,0). Counting precisely two shared vertices yields D A^t ≤ t! 2^D with D=C(k,2). The antitonicity of Mathlib's positive Stirling sequence gives t! ≤ 6t(t/e)^t. Since 12t≤D and 2^D=2[(√2)^(k+1)]^t, extracting the positive t-th root gives A≤(t/e)(√2)^(k+1). Finally (√2)^(k+1)≥3k absorbs the omitted two linear terms. Thus improving only the uniform local-lemma degree or probability factor within these tests cannot raise even their leading linear prefactor above √2/e. The actual Ramsey number can be larger.

The optimized sequence itself has a well-defined limit. Let M(k) be the largest n≥k passing 6 L(n,k)≤2^C(k,2) for k≥3. The set is nonempty since n=k passes and finite by the falling-factorial bound. Its successor fails even the coarser Spencer criterion, so the lower asymptotic estimate for a failing threshold applies. The finite upper ceiling above bounds M(k) in the opposite direction. The staged theorem is

    lim M(k) / (k (√2)^k) = √2 / exp(1).

The separate canonical transfer states M(k) < diagonalRamsey(k). Both inequalities for the limit concern M(k). Only the lower estimate transfers to the true Ramsey numbers. 

The normalized root M(k)^(1/k) thus tends to √2. For the true R(k), let E(k) = [R(k)/M(k)]^(1/k). The staged canonical identity and equivalence are

    R(k)^(1/k) → L  iff  E(k) → L/√2.

They identify the exact remaining exponential factor beyond the optimized construction. Establishing a limit for E(k), or its value, remains open. In particular a subexponential ratio R(k)/M(k) would suffice for the special value √2.
