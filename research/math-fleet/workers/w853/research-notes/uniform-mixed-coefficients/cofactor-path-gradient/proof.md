# Adjacent band derivatives of a positive Toeplitz permanent

Let (n ≥ 3), let (w_1,…,w_{n-1}>0) in any order, and give the symmetric matrix (A) diagonal zero and entries (A_{ij}=w_{|i-j|}) off the diagonal. Write (P(w)=per(A)), (g_d=∂P/∂w_d), and (B=max_{1≤j<n-1} max(w_{j+1}/w_j,w_j/w_{j+1})). Then, for (1≤d≤n-2),

    (n-d) g_{d+1} ≤ B³ (n-d-1) g_d.                       (1)

Both the factor counting band lengths and the normalization are exact when all weights agree.

## Cofactor comparison

Write C(i,j) for the ordinary permanent of the submatrix deleting row i and column j. For i distinct from j and j+1, consider a derangement σ having σ(i)=j. Its contribution to C(i,j) is the product of its edge weights excluding the distinguished edge i→j. This describes all its nonzero terms. With τ=(j j+1), the derangement τστ has distinguished edge i→j+1. Conjugation is an involution, so this is a bijection with the terms of C(i,j+1).

Only edges incident on j or j+1 can change weight. At most four oriented edges are incident on these vertices, including the distinguished edge. Among the remaining at most three, an edge between the two vertices retains its length. Every other changed length moves by exactly one. Each term of either minor is therefore at most B³ times its paired term. The comparison also holds for adjacent row indices with a fixed distinct column, by transposition. Every off-diagonal minor is positive since any prescribed oriented edge between distinct vertices extends to an n-cycle.

## Summation along a band

Put L=n-d, x_i=C(i,i+d) for 0≤i<L, and y_i=C(i,i+d+1) for 0≤i<L-1. The two cofactor comparisons imply y_i≤B³ min(x_i,x_{i+1}). For any finite path of nonnegative x_i, choose a maximum at p. Bound each edge minimum to the left of p by the value at its left endpoint and each one to the right by the value at its right endpoint. Thus

    sum min(x_i,x_{i+1}) ≤ sum x_i − max x_i ≤ (1−1/L) sum x_i.

The partial derivative is g_d=2 sum x_i by the cofactor formula and symmetry. These inequalities give (1).

## Global and restricted rearrangements

Let 0<s_1≤…≤s_{n-1}. If (s_{n-1}/s_1)³ < (n-1)/(n-2), assigning these weights in increasing band order strictly minimizes P among all assignments whose weighted matrix differs from the natural one. With a weak spread bound the natural order is a minimizer. To see this, sort any inversion on consecutive bands d,d+1 by linearly interpolating the exchange. Throughout this segment B≤s_{n-1}/s_1, and (n-d)/(n-d-1)≥(n-1)/(n-2). Equation (1) gives g_d>g_{d+1} under the strict bound. The derivative along sorting is (w_d-w_{d+1})(g_{d+1}-g_d), strictly negative for unequal weights. Repeated adjacent exchanges terminate in the natural assignment.

There is a useful local variant. Write q=max s_{j+1}/s_j. For permutations f with |f(d)-d|≤b, the weaker hypothesis q^{3(2b+1)} < (n-1)/(n-2) suffices. In an adjacent inverted pair u=f(d)>v=f(d+1), moving v left and u right preserves the displacement bound: v≥d+1-b≥d-b, v<u≤d+b, u>v≥d+1-b, and u≤d+b≤d+1+b. Every pair of neighboring bands in both assignments hence has label gap at most 2b+1. The inequalities w_j≤q^{2b+1}w_{j+1} and their reversals are linear and persist on the segment between assignments. Apply (1) with that bound on B. In particular for fixed b, the weights s_j=exp(cj/n) satisfy the restricted hypothesis whenever 0<c<1/[3(2b+1)]: log((n-1)/(n-2))≥1/(n-1)>1/n.

This result covers arbitrary increasing weights in its stated range. The registered original assigns s_j=j and quantifies over every assignment and order. The new inequalities alone leave that original open. Prior W853 work includes independent coefficient comparisons near equal weights and large-order adjacent swaps for the integer profile. The argument here uses nonperturbative cofactor ratios and applies to the entire permanent. The accompanying exact integer replay enumerates all derangements for 96 band profiles in orders 3 through 8 and tests the individual path comparisons, path sums and band derivatives.
