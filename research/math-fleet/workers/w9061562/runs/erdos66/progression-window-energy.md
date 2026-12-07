# Mean-square convergence on all long arithmetic progressions

For each c>0 there is a single set A of nonnegative integers such that, for the ordered count r_A and e_t=r_A(t)−c log(t+1),

    sup over n≥0, d≥1 of   Σ_{j<H} e_{n+jd}² / Σ_{j<H} log²(n+jd+2)
        → 0 as H→∞.                                                        (1)

The supremum is joint over all integer first terms and positive integer differences. The common difference may grow arbitrarily quickly with H. In fact the ratio is O_c(1/H+1/log(n+Hd+2)) for each progression of length H≥2. Cauchy–Schwarz implies the analogous uniform asymptotic for the count summed along the progression, normalized by c Σ log(n+jd+1), as H→∞.

We give a proof for the same independent set as in [the interval theorem](local-window-energy.md). Write p_x=min(1,sqrt(c/π) sqrt(log(x+2)/(x+1))). That note proves E r_A(t)=c log(t+1)+O_c(1) and, almost surely, r_A(t)=O_c(log(t+2)) at every t after absorbing finitely many terms.

## A simultaneous estimate for logarithmic blocks

Work dyadically at N≤max(n,d)<2N with B=ceil(log(8N)), J=ceil(N^(1/10)), T=30. We prove almost surely eventually, simultaneously across these n,d, that

    Σ_{0≤j<B} e_{n+jd}² ≤ C_c log²(8N).                                   (2)

If n<N then d≥N, and we temporarily omit j=0; its error is O_c(log(8N)) by the interval result. Every remaining target t is between N and 2N(B+1), so E r(t)≤2(c+2)log(8N) for large N.

For each d≤2N partition each residue a=0,...,d−1 into cells {a+d(qB+s): 0≤s<B}, q≥0. In every cell delete entries x<J and retain its first T selected remaining entries. For a fixed d the retained cells are independent. Almost surely eventually none of the caps for any of these d deletes an entry above J. Indeed, for each d the chance of any cell overflow is bounded by

    Σ_C (Σ_{x∈C,x≥J} p_x)^(T+1) ≤ B^T Σ_{x≥J} p_x^(T+1).

The latter infinite tail is O_c(B^T (log J)^((T+1)/2) J^(-(T−1)/2)), by integral comparison. Including all d costs a factor at most 2N. With T=30 the exponent of N is 1−29/20<0, so the probabilities are summable over dyadic N.

Also almost surely eventually every interval of length J+2 in [N/2,∞) has at most two selected elements. Count triples by their smallest element and bound the probability by O_c(J² Σ_{x≥N/2} (log(x+2)/(x+1))^(3/2)) = O_c(N^(-3/10)(log N)^(3/2)). Hence, for each target t≥N, deleting the low entries x<J costs at most four ordered pairs: any high partner is in [t−J,t]. This comparison is uniform also when the targets in one progression are physically far apart.

Discard same-cell contributions from the capped counts. All eligible cell pairs require a+b≡n (mod d) for their residues a,b. For each fixed a there is one partner residue b. If the cell indices in those residues are q,q', the admissible q+q' lie in at most three consecutive integers, by the interval length B of the progression index j. The simple graph of distinct interacting cells thus has maximum degree at most three and admits a greedy colouring with five matchings. A self-cell must solve 2a≡n (mod d), giving at most two residue choices. For a given residue at most two cell indices qualify (since 2q belongs to three consecutive integers). At most four self-cells contribute and their total ordered count over the entire progression is at most 4T².

Let R* be the resulting vector of counts on the retained targets. Its Euclidean distance from the original vector is at most 4√B+4T² on the good events. To compare its deterministic expectation, deleted low pairs cost O_c(J sqrt(log N/N)) per target, using t≥N and the eventual decay of p_u. For a pair entirely above J, conditional on the selection of its endpoints, cap-deletion requires at least one extra selected entry in one of the cells (there are at most two specified elements, and T≥2). The probability is O_c(B sqrt(log J/J)); this bound applies also to a diagonal. Summing over the original pairs changes any coordinate of the mean by o(1), since its unmodified mean is O_c(log N). Removing the capped self-cell contributions costs at most 4T² in the Euclidean norm of the mean vector. These facts and the O_c(1) exact-centering error yield a Euclidean centering error O_c(√B+T²).

For a fixed Euclidean unit vector w on the retained indices, the scalar ordered contribution Z_e of a cell edge e is twice the sum of the appropriate w_j over at most T² unordered pairs. Its absolute value is ≤2T². By Cauchy–Schwarz, Z_e²≤4T² times the sum of the corresponding w_j² over these pairs. Summing over all edges bounds the sum of their variances by 8T²(c+2)log(8N), since the uncapped expected coordinate counts bound the available pairs. Each centered edge has absolute bound 4T². In each of the five matchings apply Bernstein's inequality at threshold K_c log(8N). A sufficiently large fixed K_c gives a two-sided tail ≤2(8N)^(-12), uniformly in n,d,w. Take a half-net of the Euclidean sphere with at most 5^B points and union bound over the five matchings and ≤(2N+1)^2 choices of n,d. The resulting failure probabilities are summable over dyadic N. Net duality, the preceding comparisons and the optional first coordinate prove (2).

## Removing the logarithmic block length

For arbitrary n,d partition the indices of a length-H progression into complete blocks, starting each at its actual first term u and giving it B(u,d)=ceil(log(8N(u,d))) terms, where N(u,d)≤max(u,d)<2N(u,d) is dyadic. There is at most one final partial block. Finitely many small choices of (u,d) have finite cost. For every complete block, its energy from (2) is O_c(Σ log(t+2)) over its indices: its length is comparable to log(max(u,d)+2), and all but possibly its first term satisfy t≥max(u,d). For a remaining partial block use the full energy bound O_c(M²), with M=log(n+Hd+2). Thus the total numerator of (1) is O_c(HM+M²). For H≥2 the last at least floor(H/2) terms have log(t+2) bounded below by an absolute positive multiple of M, uniformly in n,d. This gives the quantitative ratio claimed above. As M≥log(H+2), (1) follows. In particular, for every fixed relative-error threshold, the fraction of exceptional terms tends to zero uniformly over long arithmetic progressions.

The estimates use the ordinary probability and analytic proof in the interval note and make no claim of priority. The registered single-integer asymptotic and its Lean proof remain open.
