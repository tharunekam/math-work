# The global mean-square constant for the independent witness

For each c>0 the same random A used in [local-window-energy.md](local-window-energy.md) has, almost surely,

    lim_{N→∞}   Σ_{n≤N} (r_A(n)−c log(n+1))² / [c Σ_{n≤N} log(n+1)] = 2.       (1)

This places the infimum of the possible prefix limsup constants, for a fixed prescribed c and arbitrary sets A, between 1+5·10⁻¹³ and 2, using [the universal obstruction](strict-square-root-obstruction.md). It also gives an example simultaneously attaining the progression-window estimates. The proof concerns the independent model and asserts no pointwise logarithmic asymptotic.

For n fixed its unordered off-diagonal pairs form a matching of integers, so the count is twice a sum of independent Bernoulli variables with success probabilities q_{ij}=p_i p_j, i<j, i+j=n, plus an independent diagonal indicator on even n. The mean is c log(n+1)+O_c(1) by the interval note. For every such pair max(q_{ij})=O_c(sqrt(log(n+2)/(n+1))) since at least one endpoint is ≥n/2. Thus Σ q_{ij}²=o(1). The diagonal discrepancy is bounded by an absolute constant, and

    Var(r_A(n))=4 Σ q_{ij}(1−q_{ij}) + Var(diagonal)=2c log(n+1)+O_c(1).

Consequently for U_N, the numerator in (1), we have E U_N=2c Σ log(n+1)+O_c(N).

We bound its variance by resampling one indicator at a time. Write U_N^{i,b} for its value with indicator i fixed to b, 0≤i≤N. Let M_N=1+Σ_{j≤N,j≠i} X_j and D_N=1+max_{n≤N}|r_A^{i,0}(n)−c log(n+1)|. Changing bit i creates contributions only at sums i+j with another selected j, or at 2i. At each affected sum the count changes by at most two, so

    |U_N^{i,1}−U_N^{i,0}| ≤ 8 M_N D_N.

The independent-bit variance bound (Efron–Stein, or the conditional-variance martingale inequality) gives

    Var U_N ≤ Σ_{i≤N} p_i(1−p_i) E[(U_N^{i,1}−U_N^{i,0})²].

Uniformly in i, E M_N⁴=O_c(N² log²(N+2)): expand its fourth power into factorial moments, each bounded by the corresponding power of Σ p_j=O_c(sqrt(N log(N+2))). We also have E D_N⁴=O_c(log⁴(N+2)). To see this, each r_A^{i,0}(n) is bounded by twice its matching count plus one; the expected matching count is O_c(log(N+2)). Its exponential moment at 1 is at most exp((exp(1)−1) times that expectation). Markov and a union bound over n≤N give P(D_N>C_c log(N+2)+x)≤exp(−x/2) for x≥0 after increasing C_c. Integrate the tail for the fourth moment. Cauchy–Schwarz bounds E(M_N²D_N²)=O_c(N log³(N+2)) without requiring their independence. It follows that

    Var U_N=O_c(N^(3/2) log^(7/2)(N+2)).

Chebyshev at N=k⁴ gives summable probabilities for each fixed positive relative error on the N log N scale. By Borel–Cantelli, intersecting over rational errors, the claimed limit holds almost surely along k⁴. Both numerator and denominator are nondecreasing, and the denominator at (k+1)⁴ divided by that at k⁴ tends to one. Squeezing proves (1) for every N.

All source model definitions and the bounded centering error appear in the interval note. This is an ordinary proof.
