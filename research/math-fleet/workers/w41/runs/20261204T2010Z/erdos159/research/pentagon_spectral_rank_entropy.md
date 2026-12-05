# Growing support ranks in every maximum independent set

Let G be a finite simple graph with no four-cycle as a subgraph, let I be any maximum independent set, and put a=|I|. For v outside I, its support is S_v=N(v)∩I and its rank is |S_v|. Let M count outside vertices of rank at most an integer K≥1. For M≥exp(2K) we have

    K M^((K+1)/(2K)) ≤ 576 e a.                                  (1)

Here e is Euler's number. The constant is independent of K. This sharpens the growing-rank dependence of the previous bound M^((K+1)/(2K)) ≤ 32a in heterogeneous-anchor-thinning.md. That earlier result already includes the cumulative bound and the fixed-rank exponents. The change in (1) comes from retaining a logarithm of the sampled mean degree. This is a hand proof for the unrestricted graph. It leaves the fixed-exponent Ramsey problem open.

## An elementary bound for the sampled graph

For a nonempty C4-free graph Y with N vertices and mean degree d,

    α(Y) ≥ (N/96) log₂(8+d)/(8+d).                                (2)

First assume that every degree is at most D, for an integer D≥4. Choose an independent set uniformly from all independent sets and choose v uniformly from the vertices, independently. Write p for the probability v is occupied. Condition, for each v, on the selected vertices outside its closed neighborhood. Let Z be the number of neighbors with no occupied exterior neighbor. The available neighbors induce a matching together with isolated vertices because a path of length two inside N(v) would give a four-cycle. If the number of independent sets of these Z vertices is W, the conditional probability of occupying v is 1/(1+W) ≥ 2^(−Z)/2. Conditional also on omitting v, each available neighbor has occupancy at least 1/3 under the uniform law on that matching. Omitting v has probability W/(1+W)≥1/2, so the conditional expected number of occupied neighbors is at least Z/6. Summing at a random root gives E Z ≤ 6Dp. Jensen's inequality now gives p≥2^(−6Dp)/2. If p<log₂(D)/(12D), the right side exceeds 1/(2√D), greater than log₂(D)/(12D). Thus α(Y)≥N log₂(D)/(12D).

For a general Y remove vertices of degree above 2d, retaining at least N/2 vertices. Use D=max(4,ceil(2d)) on the induced graph. The bounds √(8+d)≤D≤2(8+d) give (2).

## Thinning and expectation

Use any nonempty outside family B of size m and anchor probabilities t_i in (0,1]. Write h_v=∏_{i∈S_v} t_i and fix 0<r≤min h_v. Sample a set T of independent anchor choices and retain an eligible v, meaning S_v⊆T, with additional independent probability r/h_v. Denote the retained graph by X. Then E|V(X)|=mr. Any independent set of X can be added to I∖T, so E α(X)≤E|T|=Σ t_i.

For completeness, E[2|E(X)|] ≤ 2|E(G[B])|r² + m(r−r²). An edge with disjoint supports has probability r² and one sharing i has probability r²/t_i. At most one neighbor of v shares any fixed i∈S_v with v, by common-neighbor uniqueness. The total excess in ordered edges is at most r² Σ_v Σ_{i∈S_v}(1/t_i−1) ≤ r² Σ_v(1/h_v−1) ≤m(r−r²). This is the overlapping-edge estimate in the earlier heterogeneous-thinning note.

The function f(d)=log₂(8+d)/(8+d) is positive, decreasing and convex for d≥0. Weight the law of nonempty X by |V(X)|/(mr). Under the weighted law its mean degree has expectation 2E|E(X)|/(mr), at most 1+2r√m, using |E(G[B])|≤m^(3/2). This last elementary C4 bound follows by counting unordered pairs of neighbors, each having at most one common neighbor, and applying Jensen to the degrees. Empty samples contribute zero to E α(X). Equation (2) and Jensen therefore imply the full sampling inequality

    Σ t_i ≥ (mr/96) log₂(9+2r√m)/(9+2r√m).                       (3)

To obtain (1), take B to be the M vertices of rank at most K and choose r=exp(K)/√M and t_i=r^(1/K) for all i. The size hypothesis ensures r≤1 and h_v≥r. Since 9+2exp(K)≤6exp(K) and log₂(9+2exp(K))≥K, (3) yields a e M^(−1/(2K))≥K√M/576.

## An unconditional rank-quantile consequence

Suppose n=|V(G)| ≥ a²/(B log² a) for a fixed B>0 along a sequence with a→∞; log is natural here. For every fixed η∈(0,1), constants c=c(B,η)>0 and C=C(B,η) exist such that fewer than ηn outside vertices have rank below c log a and at most ηn have rank above C log a, for every maximum I.

Indeed, if at least ηn vertices have rank at most K=floor(c log a), then log√M ≥ (log a)/2 for all sufficiently large a. Choose c<1/2 and use (1). The function k exp(log(√M)/k) decreases for k≤log√M, so

    576 e sqrt(B/η) log a ≥ 576 e a/√M ≥ K M^(1/(2K))
                            ≥ c log a exp(1/(2c)).

Choose c so the final coefficient exceeds the first. For the upper tail, common-neighbor uniqueness gives Σ_{v outside I}|S_v|(|S_v|−1)≤a(a−1). Thus the number exceeding C log a is at most 2a²/(C² log² a) ≤ 2Bn/C² for large a. This proves the two estimates with C²≥2B/η.

The same argument gives the implicit bound K exp(log(√M)/K)≤576 e a/√M whenever M≥exp(2K), including sequences below the logarithmic envelope. When n=a²/b and b grows much faster than log² a, it allows a growing range of support ranks. No fixed upper bound on those ranks follows.

## Finite replay

Run `node pentagon_spectral_rank_entropy_check.js`. The adjacent JSON records the output. The program enumerates every labeled C4-free graph on one through six vertices and every maximum independent set in those graphs. It checks both hard-core moment inequalities by counting whole independent sets, then evaluates exact dyadic thinning laws over each distinct nonempty cumulative rank class. This verifies the finite probabilistic identities used in the proof. The differential inequalities and asymptotic quantile conclusion are established by the argument above.
