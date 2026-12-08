# Degree-shifted Gram mixing and trimmed logarithmic anchors

Independent W16 support, extending BoundaryConferenceSubsetMixing.md at f8b3d47b6c965685e813c3916c52008bd704cf80. This is a finite graph inequality and conditional asymptotic consequence, not a proof of the Erdős 77 limit. The prior signed Gram identity and Goodman energy estimate are the inputs.

## 1. Cancel the off-diagonal degree term exactly

Use the prior notation: A symmetric signed adjacency with zero diagonal on n>=3 vertices; q=A1; Q=sum_i q_i^2; same-color edge-codegree cap T; slack s=4T+5-n>=0 and deficits delta_ij=T-c_ij>=0. The prior identities are

    3Q <= n(n-1)s,
    (A^2)_ij = s-1-4 delta_ij - A_ij(q_i+q_j)  (i != j).

Set B=A+diag(q). Direct multiplication gives

    (B^2)_ij = s-1-4 delta_ij                  (i != j),
    (B^2)_ii = n-1+q_i^2.

Thus the signed-degree term has disappeared from every off-diagonal entry, without any uniform degree assumption. For any nonempty subset S of size m, x=1_S, put Q_S=sum_{i in S} q_i^2 and U_S=sum_{i in S} q_i. Sum over ordered pairs in S:

    ||Bx||^2 <= m(n-m+s(m-1))+Q_S = H_S.       (1)

For z=x^T A x, Cauchy-Schwarz implies

    |z+U_S|^2 <= m H_S.                       (2)

More generally for any nonempty subset T0 disjoint from S, of size l, the diagonal shift vanishes in the cross term. Hence the signed red-minus-blue edge count E(S,T0) satisfies

    |E(S,T0)|^2 <= l H_S.                     (3)

This bound is also valid with S and T0 swapped; use the smaller right side. All statements are finite and deterministic.

## 2. Trim once; preserve good rows throughout greedy selection

For D>=0 let G={i: |q_i|<=D} and g=|G|. For D>0, g>=n-Q/D^2 by counting the energy on removed vertices. If Q=0 take D=0 and G=V. For every nonempty S subset G, (2) and the triangle inequality give

    |z|/m <= D+sqrt(n-m+s(m-1)+D^2).           (4)

The exact expression with |U_S|/m and Q_S/m can be stronger. Unlike the previous global-energy estimate, (4) is uniform at smaller scales after one fixed trimming step. For each color separately the average degree in S is (m-1 +/- z/m)/2. For a real h in [1,g], set

    eta=(1+D)/h+sqrt((n+D^2)/h^2+s/h).

For m>=h, the relative degree loss in (4) is at most eta. If eta<1 and g*((1-eta)/2)^t>=h for an integer t>=1, the previous greedy nested-neighborhood argument, now starting with G, constructs a monochromatic t-clique in each prescribed color with at least g*((1-eta)/2)^t same-color common exterior neighbors. The reservoir always stays inside G and contains none of the chosen vertices. For a diagonal r-Ramsey avoider and t<r, setting U=R(r-t,r)-1 proves

    g(1-eta)^t <= 2^t U.                      (5)

## 3. Improved logarithmic scale

Suppose n tends to infinity, s<=n^(1-epsilon) with fixed 0<epsilon<=1, and t=floor(c log_2 n)<r with fixed 0<c<min(1/2,epsilon/2). For Q>0 take D=sqrt(Q/n)*log_2 n and G as above. Then g>=n(1-1/(log_2 n)^2); if Q=0 take D=0 and g=n. By Goodman, D<=n^(1-epsilon/2) log_2(n)/sqrt(3). Take h=g/2^(t+1), eventually >=n^(1-c)/4. Consequently

    1/h = O(n^(c-1)),
    D/h = O(n^(c-epsilon/2) log n),
    n/h^2 = O(n^(2c-1)),
    D^2/h^2 = O(n^(2c-epsilon) (log n)^2),
    s/h = O(n^(c-epsilon)).

Every term decays polynomially up to logarithmic factors. Thus eta=o(1/log n) and (1-eta)^t>=1-t eta>=1/2 eventually. The finite greedy condition holds and (5) implies

    n <= (1+o(1)) 2^t (R(r-t,r)-1).

At exact saturation the same conclusion holds for every c<1/2 (unchanged). For polynomial nonzero slack this improves the earlier sufficient epsilon/3 coefficient to epsilon/2. The crucial change is discarding exceptional degree rows once, with o(n) cost, and cancelling the degree term in the Gram matrix; no independence or assumption about the induced graph itself attaining the same cap is needed.

## 4. Scope

The global slack hypothesis is still unproved for arbitrary Ramsey-critical graphs. Neither the diagonal root limit nor a prize result follows unconditionally. The matrix shift and use of Cauchy-Schwarz are elementary; no literature novelty claim is made. The exact integer replay checks the identities and finite estimates for all labeled graphs on 3 through 6 vertices and the disjoint-set bound on orders 3 through 5, twice. The Lean candidate isolates the off-diagonal cancellation and absolute-value transfer, not the full graph/asymptotic argument. Its pinned strict native replay is required before crediting it as kernel accepted.
