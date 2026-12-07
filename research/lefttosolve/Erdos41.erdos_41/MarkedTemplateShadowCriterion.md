# Ordered marked recurrence: rational shadow criterion and exact cloning dichotomy

w48, Erdos41.erdos_41. Written partial theorem, not kernel-verified. No finite deadline search repeated.

## Exact rational local normal form

Let an integer ordered template x_1<...<x_m have a matrix M of integer rows summing to zero and prescribed shifts d=Mx. Put g_i=x_(i+1)-x_i and B_(e,i)=sum_(j>i) M_(e,j), so Bg=d. For reduced quartic marks x_i+x_j-x_k-x_l=d_e, allowing repeated vertices, |B_(e,i)|<=2; for marked differences of triple sums the bound is 3. An increasing homogeneous shadow means a positive rational gap vector h with Bh=0. The shadow need NOT be B3.

Suppose |B_(e,i)|<=L, L>=1, |d_e|<=H, rank B=r. There is a rational correction c supported on at most r gaps, with Bc=d and ||c||_infty <= r! L^(r-1) H for r>0; all denominators divide a nonzero integer determinant of magnitude <=r! L^r. For r=0 take c=0. Indeed select independent rows R and invertible r-column submatrix R_J. Set c outside J to zero, solve R_J c_J=d_R, and use Cramer's rule (Leibniz bounds on numerator and denominator). The other rows follow by consistency d=Bg. Thus if min g_i exceeds the stated bound then g-c is a positive homogeneous shadow, and keeping the first vertex fixed changes each vertex by at most r*r! L^(r-1) H. Clearing denominators gives an increasing integral homogeneous row.

Every integer B3 set is B2 by padding, so every positive difference has a unique ordered realizing pair. In an infinite B3 set all pairs in a sufficiently remote tail have distance greater than any prescribed fixed L0: there are at most L0 realizing pairs of distances <=L0. Consequently for fixed m,H, EVERY ordered m-vertex configuration of bounded quartic shifts in a sufficiently remote tail admits a positive rational homogeneous shadow. Take a cutoff exhausting gaps <=(m-1)! 2^(m-2) H. The same holds for bounded marked triple-sum differences with 3 in place of 2. The bound is independent of the number of equations but grows factorially with template size.

## Exact dual obstruction and finite multi-copy packing

Either there is h in Q^(m-1), h_i>0, Bh=0, or there is a rational lambda such that w=B^T lambda is nonnegative and nonzero. They are exclusive by w dot h. For completeness positive kernel feasibility is equivalent by scaling to Bz=-B1, z>=0; Farkas' alternative yields B^T lambda>=0 and lambda dot (-B1)<0 in the infeasible case. Rational certificates exist for the rational systems.

For each realization Bg=d we have w dot g=lambda dot d. Let k disjoint ordered copies in one B3 set satisfy lambda dot d<=C, allowing the shifts to vary. Sort the positive entries w_(1)>=...>=w_(a)>0, and put W=sum w_(j), V=sum (2j-1)w_(j). Then

    k <= floor((2C-W)/V).

For k>0 the ak weighted gaps are all distinct positive integers by B2, including across positions in one copy. The minimum total weighted sum assigns the k smallest integers to the largest weight, the next k to the next largest, etc., by exchanging inversions. It is at least sum_j w_(j) sum_{t=(j-1)k+1}^{jk} t = (k/2)(kV+W), whereas the actual sum is <=kC. This proves the bound (no copies if C<W). More generally only the positively weighted endpoint pairs need to be distinct. Example: g_1+g_3=d implies k<=floor((d-1)/2). This gives exact LP certificates for excluding recurring ordered templates even when the shifts fluctuate in bounded ranges.

## Converse: exact cloning when the homogeneous shadow is positive

Theorem. Suppose one integer ordered row X_0 realizes Mx=d and lies in a finite B3 set A_0 (arbitrary old anchors permitted). An infinite B3 extension containing arbitrarily many disjoint ordered copies of this exact marked template exists IF AND ONLY IF the positive homogeneous shadow exists. In the positive case copies can be placed successively beyond arbitrary prescribed cutoffs with arbitrarily large minimum internal gaps.

Necessity is the dual packing bound. For sufficiency take every balanced coefficient form ell on the template vertices with positive and negative total multiplicities <=3. These are finitely many. Express each as a gap functional. It is constant on Bg=d exactly when it annihilates ker B. The positive cone in ker B is relatively open and nonempty; its finite intersection with the complements of the proper zero subspaces for the nonconstant forms is nonempty. Choose a rational direction therein and clear denominators to obtain a positive integer h. Put v_1=0, v_i=sum_{j<i} h_j. Then Mv=0, v strictly increasing, and ell(v) is a nonzero integer for every nonconstant balanced form.

At each stage the old finite B3 set A includes X_0. Assume it nonnegative after one preliminary global translation if needed. Append

    y_i=x_i+t v_i+s

for positive integers t,s. The marks are unchanged. Choose t>3 diam(A)+3 diam(X_0), enlarging to meet any requested gap lower bound. For every nonconstant form of degree <=3, |ell(x)+t ell(v)|>3 diam(A), since |ell(x)|<=3 diam(X_0). Set U=max(max A, max_i(x_i+t v_i)); choose s>3U and beyond any placement cutoff. The new vertices are strictly ordered and beyond A. A triple with k new entries has sum in [ks,ks+3U], so equal sums must have the same k.

Cancel common summands. If the new multisets agree, old B3 (padding equal-length smaller sums) suffices. Otherwise the reduced new difference is a balanced form ell with j=1,2,3 positive and negative entries, disjoint supports. A nonconstant form is excluded by the large-t bound since old remaining terms have difference <=3 diam(A). A constant form has the exact seed value D=ell(x):

* j=1 impossible, since v strictly increases and ell(v) cannot vanish.
* j=2: D is nonzero by seed B2, and not a signed old gap u-v with u,v in A. Such a gap equality would give two equal triple multisets on A by adjoining one old vertex to each side. The two positive seed occurrences are disjoint from the negative seed support, so both would have to match a single opposite-side old entry, impossible even with repetitions. The reduced new terms leave at most one old term each, so the exclusion suffices.
* j=3: no old terms remain and D!=0 by seed B3.

Thus the extension remains B3. Iterate and use that every finite collision in the union would have occurred at a finite stage. If the original seed contains negative values translate back after construction; balanced marks are invariant. This is an exact sparse construction, not an infinite critical-density counterexample.

## Relevance and limits

The official marked recurrence (merged reduction #9972 and MarkedShellRecurrence.md) produces recurrent bounded shifts and marked triple-sum patterns in disjoint shells. A fixed ordered system with no positive homogeneous shadow can occur only finitely many times, by the explicit dual certificate. Conversely every feasible positive-shadow pattern can recur indefinitely in an actual integer B3 set. Example: mark any chosen quartic relations with equal index sums on an ordered finite B3 seed; all-ones gaps give a positive shadow. Thus repeating a fixed finite ordered pattern alone cannot force a contradiction unless it has the certified obstruction; one needs either an infeasible system forced by density, growing template size, or quantitative placement costs. The displayed correction bound is too large for arbitrary growing critical blocks. The cloning construction separates blocks very widely and does not prove cubic growth.

This differs from CrossBlockFourRelationRank.md (rank of homogeneous *true four-sum* equalities and determining anchors), ConcreteFourRelationLattices.md (integral physical relation lattice), DetachedGapFeasibility.md (single fixed gaps), and MarkedShellRecurrence.md (limiting recurrence and mark separation). It gives a positive-cone criterion, exact rational bounded-shift normal form and a converse valid for arbitrary balanced finite marked systems with one seed B3 realization. The broader inventory and comparison are capped; historical novelty is limited to inspected notes. The unrestricted root remains open.

## Regression

Local deterministic exact Sympy/integer regression passed: 40 positive templates, 120 appended exact clones, 320 pivot normal forms including 120 increasing shadows, 1654 dependent equations, 28217 generic form checks, 843 unchanged mark checks, 40630 distinct positive differences, 439412 enumerated unique triple sums, and 2257 multi-copy dual packing checks. This is not Lean verification.
