# Every cubic-density subrow of the independent rounding has six-site collisions

Let nonnegative cell weights w_n on the positive integers satisfy the following bounds with constants independent of N and of the integer target:

- W_N=Σ_{n≤N}w_n=O(N^(1/3)) and Σ_n w_n²<∞.
- For each choice of signs, the three-site convolution Σ_{±a±b±c=t}w_a w_b w_c is bounded uniformly in t. The analogous two-site convolutions are uniformly bounded.

The weights from the endpoint shell model satisfy the square-sum bound: on shell R≤n<QR their largest weight is O(R^(−1/3)(1+log_Q R)^(−17)) and their total is O(R^(1/3)). The assumed ternary estimates are the model's signed convolution bounds after integer rounding. The two-site bounds also follow by fixing the site on the largest shell, at most one solution after the other variable is fixed, and summing the shell estimates. Single weights are bounded by the square-sum bound.

Fix θ>0 sufficiently small that θ sup_n w_n≤1/2. Form B by selecting the sites independently with probabilities θw_n. Then, almost surely, for every sufficiently large N the largest subset of B∩[1,N] having no six distinct sites a,b,c,d,e,f with a+b+c=d+e+f has at most

    O_θ((N log N)^(1/4))

sites. This conclusion holds simultaneously for all subrows, including choices made after viewing the entire realization. In particular any Sidon deletion of this candidate still has no further B₃ subrow with a positive cubic lower counting constant. Ordinary B₃ implies the six-distinct avoidance used here.

## A finite weighted edge bound

Write L=N² and give ordinary site n exactly ceil(Lw_n) distinguishable clones. A simple six-uniform hypergraph H has as edges all choices of clones from six distinct sites admitting an equal-sum partition into triples. Multiple possible partitions define just one edge per clone set.

For any set U of clone vertices let u_n be the fraction of L clones retained over n, m=Σu_n=|U|/L, and E=e(H[U])/L⁶. Thus 0≤u_n≤w_n+1/L. Its sum of squares and all its binary and ternary signed convolution suprema are bounded by constants independent of U and N. Indeed, when expanding a padded convolution, charge one padding factor 1/L, fix the other indices, and solve for the remaining index. The ternary perturbation is O((W_N+N/L)²/L) and the binary perturbation is O((W_N+N/L)/L).

Let K be the maximum of the signed ternary convolution suprema of u and B₂=Σu_n². The exact finite inequality

    720 E ≥ m⁶/(3N) − 15 B₂ m K

also holds for arbitrary nonnegative finite weights, with E then equal to the sum of products of six weights over qualifying unordered six-site supports. To prove it, form the ordered three-sum histogram T. Its mass is m³ and it has at most 3N bins, so Σ T(t)²≥m⁶/(3N). A prescribed equality between two slots on the same side contributes at most B₂ m K, by fixing the double and the remaining singleton on that side. An equality between opposite-side slots cancels them, leaving a weighted four-slot equality; fix one of the four and bound its three signed partners by K. There are fifteen choices of the equal-slot pair. Every six-distinct ordered comparison has one unordered support and at most 6! ordered versions. In particular E≥c m⁶/N−C m uniformly.

The maximum j-codegree of H[U], for j=2,…,6 in order, is at most constants times

    L⁴ m,  L³,  L²,  L,  1.

Multiple forced clones over one site give zero. Otherwise assign forced sites to distinct slots in the six-variable equation. For j=2, one free variable costs m and three signed variables remain. For j=3 the three signed variables are bounded outright. The two-site estimate, the single-site bound and the deterministic fully fixed equation handle the remaining cases. Also E(H)≤C W'³=O(N), with W'=Σ ceil(Lw_n)/L, by fixing one positive triple and applying the ternary cap to its partner.

## Containers with changing density

Use Saxton and Thomason, *Hypergraph containers*, Theorem 6.3. For a fixed uniformity r, resources can be stated as follows. Above an edge cutoff e₀, choose τ(U)<1/2 so that all codegree ratios Δ_j/(d_U τ(U)^(j−1)) are sufficiently small absolute constants, where d_U is the induced average degree. There are containers covering every independent set, all with at most e₀ edges. Their logarithmic number is at most a constant times the sum, over geometrically increasing edge cutoffs e_i starting at e₀, of the supremum of |U|τ(U) log(1/τ(U)) for e(H[U])≥e_i. This maximum-codegree condition implies the theorem's averaged codegree condition directly. See [the authors' paper, section 6](https://api.repository.cam.ac.uk/server/api/core/bitstreams/4e7af37c-3833-4daf-89c9-b854b7bcc62e/content).

Set M=A(N log N)^(1/4), E₀=κ M⁶/N and e₀=L⁶ E₀, where κ is a fixed sufficiently small positive constant and A is sufficiently large depending on the weight constants and θ. The preceding lower bound implies that every container with at most e₀ edges has at most LM vertices for large N. If H itself has at most e₀ edges it is the single required container.

In every remaining induced hypergraph with E≥E₀, the same lower bound implies m=O((NE)^(1/6)). To see this also when the linear error dominates, then m=O(N^(1/5)), already smaller than a constant times (NE₀)^(1/6). In particular m/E=O(N/M⁵)=o(1). Since d_U=6 L⁵ E/m, put

    L τ(U) = K₀ max(m²/E, (m/E)^(1/5)).

A sufficiently large fixed K₀ handles all codegrees. For j=2 the ratio is O(m²/(E Lτ)). For j=3,…,6 it is O((m/E)/(Lτ)^(j−1)); the fifth root controls all four because m/E≤1. We have m²/E=O(N/M⁴) and hence τ<1/2. Its logarithm satisfies log(1/τ)=O(log N): when E>0, m≥1/L and E=O(N).

The important entropy estimate is

    |U| τ(U) = O(m³/E + m^(6/5)/E^(1/5))
             = O(sqrt(N/E) + N^(1/5)).

The first term sums geometrically over Theorem 6.3's cutoffs. The other is needed O(log N) times, since E(H)=O(N). Consequently

    log(number of containers) = O((N/M³) log N + N^(1/5) (log N)²).

The first term is O(M/A⁴), and the second is o(M).

## Independent sampling and all subrows

Select each clone independently with probability 2θ/L. Each ordinary site is active if at least one clone is selected. Its probability is at least 1−exp(−2θw_n)≥θw_n. Different site occupancies are independent. Thus the original Bernoulli field through N is stochastically dominated, as a product measure, by occupied sites of this clone experiment. There is no need to use a single clone experiment for different N.

Each container has mean sample size at most 2θM, and a binomial Chernoff bound puts its chance of containing at least 8θM selected clones below exp(−cθM). Increase A to absorb the container entropy, leaving exp(−c'θM) after union over all containers. Any six-distinct-free set of occupied sites can choose one selected clone at each site. Its selected clones form an independent set inside some container. This proves the same tail for the existence of any subrow of the original sampled set above the size threshold. The bounds are summable on dyadic N. Borel–Cantelli and monotonicity between consecutive dyadic endpoints give the asserted almost-sure estimate.

This establishes an obstruction to deleting all six-distinct collisions from the independently sampled row. Deterministic or dependent constructions for the unrestricted Erdős question remain open. The companion integer audit checks the finite supersaturation inequality, direct six-site mass, all lower-order signed caps and every fixed-set codegree at small ranks; the asymptotic container argument is a mathematical proof.
