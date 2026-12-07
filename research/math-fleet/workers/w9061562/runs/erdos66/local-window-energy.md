# Local mean-square approximation at the logarithmic scale

For each c>0 there is one set A of nonnegative integers and a constant D_c such that its ordered pair counts satisfy, for every integer n≥2,

    Σ_{0≤j<ceil(log(n+1))} [r_A(n+j)−c log(n+j+1)]² ≤ D_c log²(n+1).       (1)

In particular every interval of length tending to infinity has asymptotic mean-square relative error zero, uniformly over its starting point, when the denominator is the sum of log²(t+2) over the interval. A proof of this consequence is given below. The main statement includes intervals of logarithmic length starting at *every* integer. Its window-energy order cannot be replaced by little-o for every start: tiling a long interval by these logarithmic blocks would contradict the universal prefix mean-square lower bound of [strict-square-root-obstruction.md](strict-square-root-obstruction.md). A pointwise error comparable to log n at an isolated location is still allowed by (1).

## Random model and exact centering

Use independent Bernoulli indicators X_i with probabilities p_i=min(1,k sqrt(log(i+2)/(i+1))), k=sqrt(c/π). The same A is used for every n. The expectation of the ordered count at t is c log(t+1)+O_c(1). Here are details on the bounded error. In the convolution of p with itself, removing the minimum changes only finitely many endpoint terms, uniformly O_c(1) in total. Write T=t+2, a=i+1, b=T−a. Replacing log(a+1),log(b+1) in the geometric mean by log T changes it by at most log(T/a)+log(T/b)+O(1). The sum of those errors with weights (ab)^(-1/2) is O(1): on a≤T/2 use the integral comparison for the decreasing function a^(-1/2)log(T/a), and reflect the remaining half. The sum of (ab)^(-1/2) differs from π by O(T^(-1/2)) by monotone integral comparison on each side of T/2, with the endpoint integrals of order T^(-1/2). The corresponding integral is π. On even t the diagonal uses p_{t/2} instead of p_{t/2}², which changes the mean by at most one.

## A uniformly sparse part of each dyadic range

Fix a large dyadic N, let B=ceil(log(4N)), and let J be the least multiple of B at least N^(1/10). Use disjoint cells of B consecutive integers aligned at zero. The following two events hold eventually almost surely, simultaneously on all dyadic scales.

1. Every cell in [J,4N] contains at most two selected elements (including the final cell meeting that interval). A union bound over triples gives O_c(B²(log N)^(3/2) J^(-1/2)) for failure: the probability per cell starting at s is O_c(B³(log N)^(3/2)s^(-3/2)), then sum in steps of B.
2. Every interval of length at most 4N^(1/10) inside [N/2,3N] contains at most two selected elements. Count triples by their smallest member: there are O(N·N^(1/5)) possibilities, each of probability O_c((log N/N)^(3/2)).

Both failure probability bounds are summable over dyadic N. No independence between scales is needed.

Use a modified set at this scale by deleting the elements below J and retaining at most the first two selected elements per remaining cell. Modified cells are independent. On the preceding events, throughout any window [n,n+B) with N≤n<2N, deletion below J changes each ordered count by at most four: its large partners all lie in [n−J,n+B], an interval covered by event 2, and for a given sum each large partner determines its small partner. All caps above J are inactive on the needed range.

In the capped set, ignore pairs from the same cell. At most two such cells can have their self-sums intersect a window of length B: the possible values of twice their indices lie in at most three consecutive integers. Each such cell supplies at most four ordered pairs in total. Thus the resulting vector R* differs from the original vector in Euclidean norm by at most 4√B+8 on the good events.

The centering of R* can also be compared in expectation without conditioning on those events. Per target t, the mean of deleted low-high pairs is O_c(J sqrt(log N/N)), using p_i≤1 for the low endpoints. For distinct cells above J, given the two selected endpoints, each cell discards its endpoint only if two other elements in that cell were selected, an event of probability O_c(B² log N/J). The total mean of such pairs before capping is O_c(log N), so this changes the mean by o(1). The original same-cell contribution per target is O_c(B log N/N+1), since its two endpoints must be within B of t/2, with at most one diagonal. Consequently each coordinate of E R* equals c log(t+1)+O_c(1), uniformly in both N and the starting point.

## Concentration in all directions at once

Fix n and any unit vector w in R^B. For each distinct pair of eligible cell indices i<j, let Z_{ij} be the contribution of their ordered pairs to the scalar product of w with R*. Indices with nonempty possible contribution have i+j in at most three consecutive values: the cell-sum interval is [(i+j)B,(i+j+2)B−2]. Their simple graph has maximum degree at most three and can be greedily edge-coloured with five colours. On each colour the random contributions are independent.

Each edge has at most four unordered pairs. Therefore |Z_{ij}|≤8, and Z_{ij}²≤16 times the sum of w_offset² over these unordered pairs, by Cauchy–Schwarz. Summing expectations over even all edges bounds the sum of variances by 16(c+2)log(4N) for sufficiently large N (with threshold depending only on c). This follows by collecting the coefficients w_j² and using the uncapped mean upper bound and Σ w_j²=1. The bound is uniform in the unit vector. Each centered edge is bounded in absolute value by 16.

Apply the bounded-variable Bernstein inequality to each colour, with threshold K log(4N) and K=1000(c+2). The probability of exceeding this threshold in absolute value is at most 2(4N)^(-10), since K²/[2(16(c+2)+16K/3)]>10. A Euclidean 1/2-net of the unit sphere in B dimensions has at most 5^B points by the disjoint-ball volume argument. Union bounding over the net, five colours and the N candidate starts gives O(N·5^B (4N)^(-10)), summable on dyadic scales. On the complement, every such vector R*−E R* has norm at most 10K log(4N) by net duality. The two comparisons above now give (1) almost surely, with a finite random constant absorbing finitely many initial ranges. A deterministic constant depending only on c can also be obtained by choosing a realization with some finite bound. The constant is not optimized.

## All long intervals

Write L_t=log(t+2). For an arbitrary [a,a+H) put M=log(a+H+2). Partition its indices greedily into complete blocks of length ceil(log(t+1)) starting at t, with at most one remaining partial block. Treat 0,1 separately. For each complete block the right hand side of (1) is O_c(Σ L_s) on that block; for the partial block nonnegativity gives O_c(M²). The total energy is therefore O_c(HM+M²). Replacing c log(t+1) by c log(t+2) also costs only a bounded total in squared differences, absorbed in this bound. The denominator Σ L_s² is at least a constant times H M² for H≥2 by considering the final half of the interval. The resulting relative mean-square bound is O_c(1/M+1/H), uniformly in a. Cauchy–Schwarz also gives the first-moment asymptotic Σ r_A(t)∼c Σ log(t+1) on every sequence of intervals with H→∞, even when a stays bounded.

At any fixed δ>0, only O_c(δ^(-2)) positions in a logarithmic-length window can have |r_A(t)−c log(t+1)|>δ log(t+1). The proof gives no way to remove all of these positions. The critical bounded window-energy scale is compatible with the nonzero mean-square lower bounds in the separate obstruction note.

## Relationship to previous work

The Bernoulli model is classical. Erdős–Tetali, *Representations of integers as the sum of k terms*, Random Structures and Algorithms 1 (1990), DOI 10.1002/rsa.3240010302, establishes logarithmic order of representations. Táfula, *Representation Functions With Prescribed Rates of Growth*, Random Structures and Algorithms 69 (2026), DOI 10.1002/rsa.70088, proves prescribed pointwise asymptotics for suitable regularly varying functions growing faster than log. The conclusion above is a local averaged statement at the logarithmic threshold. This is an ordinary mathematical argument and makes no claim of priority or of a formal proof of the registered root.
