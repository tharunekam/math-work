# Adjacent band derivatives of a positive Toeplitz permanent

Let (n ≥ 3), let (w_1,…,w_{n-1}>0) in any order, and give the symmetric matrix (A) diagonal zero and entries (A_{ij}=w_{|i-j|}) off the diagonal. Write (P(w)=per(A)), (g_d=∂P/∂w_d), and (B=max_{1≤j<n-1} max(w_{j+1}/w_j,w_j/w_{j+1})). Then, for (1≤d≤n-2),

    (n-d) g_{d+1} ≤ B (n-d-1) g_d.                       (1)

Both the factor counting band lengths and the normalization are exact when all weights agree.

## Cofactor comparison

Write C(i,v) for the ordinary permanent minor deleting row i and column v, and put w=v+1, with i outside {v,w}. A nonzero term of C(i,v) is a loop-free bijection from all rows except i to all columns except v. Let u be the preimage of w. The following bijection to the terms of C(i,w) changes the length of exactly one weighted edge by one.

* If u differs from v, change u→w into u→v. Loop-freeness gives u≠w. The resulting term has a preimage of v distinct from w, and the rule reverses by interchanging v and w.
* If u=v, the matching contains v→w. Because row w is present and columns v and w are unavailable for a second edge, its outgoing edge is w→b for b outside {v,w}. Replace v→w and w→b by w→v and v→b. This exchanges the missing column, preserves every other incidence, and has the same inverse rule. The first edge has length one on both sides. Only the second changes length.

Thus each paired product has ratio between 1/B and B. The same comparison holds along columns by matrix symmetry. All off-diagonal minors are positive since any specified oriented edge between distinct vertices extends to an n-cycle. In order three P=2w₁²w₂, so if w₁≥w₂, the ratio g₂/g₁=B/2 realizes equality in (1). In particular the first power of B is sharp for a uniform bound of this form. This bijection strengthens the earlier conjugation bound involving the third power.

## Summation along a band

Put L=n-d, x_i=C(i,i+d) for 0≤i<L, and y_i=C(i,i+d+1) for 0≤i<L-1. The two cofactor comparisons imply y_i≤B min(x_i,x_{i+1}). For any finite path of nonnegative x_i, choose a maximum at p. Bound each edge minimum to the left of p by the value at its left endpoint and each one to the right by the value at its right endpoint. Thus

    sum min(x_i,x_{i+1}) ≤ sum x_i − max x_i ≤ (1−1/L) sum x_i.

The partial derivative is g_d=2 sum x_i by the cofactor formula and symmetry. These inequalities give (1).

## Global and restricted rearrangements

Let 0<s_1≤…≤s_{n-1}. If (s_{n-1}/s_1) < (n-1)/(n-2), assigning these weights in increasing band order strictly minimizes P among all assignments whose weighted matrix differs from the natural one. With a weak spread bound the natural order is a minimizer. To see this, sort any inversion on consecutive bands d,d+1 by linearly interpolating the exchange. Throughout this segment B≤s_{n-1}/s_1, and (n-d)/(n-d-1)≥(n-1)/(n-2). Equation (1) gives g_d>g_{d+1} under the strict bound. The derivative along sorting is (w_d-w_{d+1})(g_{d+1}-g_d), strictly negative for unequal weights. Repeated adjacent exchanges terminate in the natural assignment.

There is a useful local variant. Write q=max s_{j+1}/s_j. For permutations f with |f(d)-d|≤b, the weaker hypothesis q^{2b+1} < (n-1)/(n-2) suffices. In an adjacent inverted pair u=f(d)>v=f(d+1), moving v left and u right preserves the displacement bound: v≥d+1-b≥d-b, v<u≤d+b, u>v≥d+1-b, and u≤d+b≤d+1+b. Every pair of neighboring bands in both assignments hence has label gap at most 2b+1. The inequalities w_j≤q^{2b+1}w_{j+1} and their reversals are linear and persist on the segment between assignments. Apply (1) with that bound on B. In particular for fixed b, the weights s_j=exp(cj/n) satisfy the restricted hypothesis whenever 0<c<1/(2b+1): log((n-1)/(n-2))≥1/(n-1)>1/n.

This result covers arbitrary increasing weights in its stated range. The registered original assigns s_j=j and quantifies over every assignment and order. The new inequalities alone leave that original open. Prior W853 work includes independent coefficient comparisons near equal weights and large-order adjacent swaps for the integer profile. The argument here uses nonperturbative cofactor ratios and applies to the entire permanent. The accompanying exact integer replay enumerates all derangements for 96 band profiles in orders 3 through 8 and tests the individual path comparisons, path sums and band derivatives.

For a shifted integer profile s_j=t+j, a direct bound for a permutation of displacement at most b is B≤1+(2b+1)/(t+1) at every sorting vertex and throughout each segment. Therefore t+1>(2b+1)(n-2) suffices for this permutation class. Without a displacement restriction, (t+1)>(n-2)² suffices. The weak variants yield non-strict minimality. These formulas concern the shifted integer profile; the original has t=0.

## Two-sided normalized gradient

The same one-edge bijection gives B y_i ≥ max(x_i,x_{i+1}). Apply the path-minimum sum bound to the negated x values (or charge away from a minimum) to obtain sum max(x_i,x_{i+1}) ≥ (1−1/L) sum x_i. Consequently the ratio of successive band *averages*, [g_{d+1}/(n-d-1)]/[g_d/(n-d)], lies between 1/B and B. In order three it takes either endpoint under an appropriate ordering of the weights. The independent Lean target in lean/candidates/NormalizedCofactorPathExpected.lean isolates both summations from the combinatorial bijection. Its proof sums the bound omitting each possible vertex, so it also works for signed coefficients and a path of length zero.
