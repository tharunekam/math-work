# A single even perturbation works for almost all original square offsets

Write S(Y) for the distinct integers u=F_i+F_j²≤Y, i,j≥2, with at least one Fibonacci number odd. Fix θ₀=(5√13−15)/8, θ₀<θ≤2/5, any divergent ω(M), and any width h=h(M) with C M^(2θ)≤h≤M. In the square shell of every m∈[M,2M] except at most

    M^[2(1−18θ²/(25−10θ)−θ)+o(1)]

integer roots, there are ≫h/log M primes p in (m²,m²+h/2). For a proportion 1−o(1) of these p, put δ=p−m². When m is a prime large enough, δ is positive and even. This *one* δ works for a proportion at least

    (log h / log(2m))² − o(1)

of all eligible original offsets u∈S(2m). For each such u the perturbed target m²+u+δ has at least c log M/ω(M) representations q+F_s+F_t² with every q prime, distinct from p and from the other q. All primes and the perturbed target lie in (m²,m²+h). All the Fibonacci indices in a chosen family are mutually distinct, and one may exclude both indices of any supplied representation of u. The statement holds for each parity of u separately, using the same selected p after intersecting two density-one sets. It holds also with indexed original pairs counted separately. If the original shell convention uses the slightly smaller cutoff 2m−3, the same estimates apply by the argument below.

Consequently a perturbation on the scale M^α works simultaneously for at least α²−o(1) of *all* original offsets whenever (5√13−15)/4<α≤1 (choose a fixed eligible θ with 2θ≤α, leaving room for constants). This includes proportions above 57% at widths arbitrarily close to that threshold. If h=M^(1−o(1)) and h=o(M), then almost every original offset works simultaneously for almost every nearby base prime. For example h=M/exp(√log M) is o(2m+1), the separation of the square endpoints, and the perturbed targets keep their original parity. The unperturbed point m²+u remains a separate prime-existence question.

## Localized weighted incidences

Take the first quarter-to-half sized interval J=(m²,m²+h/2), increasing C in the statement if necessary. By the fourth-moment square-window result 4acccd9d15f5679dda66c9a86a7d2cce5cf58413, good shells have ≫h/log M primes in J; the one-form sieve also gives ≪h/log M. Put H=floor(h/4), K=log M. For the moment fix one parity of u. Use one canonical eligible pair per u∈S(H); discard the O(K) shifts whose canonical pair has equal indices. The complete classification 1644319a08a2c424cd1cd3173ba7ccd0f6e2f9dc gives ≍K² shifts of each parity, since log h≍K. For each target n make a bipartite graph on ordinary and squared Fibonacci indices: include its canonical edge for v when n−v is a prime in J. All targets with edges lie in an interval of O(h) integers and inside the original square shell. Distinct edges give distinct shifts and therefore distinct primes. Every supplied (p,u) in the truncated product contributes exactly one edge to its n.

If R_n counts edges and C_n counts pairs of edges sharing a vertex, then

    Σ R_n ≍ hK,             Σ C_n ≪ hK.

The first estimate counts pairs directly. In the second, shared coordinates produce a prime displacement F_i−F_j or F_i²−F_j². The translated two-prime sieve on any interval of length O(h) gives ≪h W(D)/(log h)², with the average of W(D) over the O(K)-length index boxes bounded uniformly. The nonzero-displacement and Fibonacci period proof is in index-disjoint-prime-representations.md, f56eb1ed898fdfaabf295633397b3235493ce639. There are O(K³) triples of indices. Keeping only one parity and restricting both primes to J can only decrease this upper bound.

For matching number ν_n, Cauchy–Schwarz on the random-order independence bound gives R_n²≤ν_n(R_n+2C_n). With t=K/ω, the fraction of supplied edges (p,u) at targets with ν_n<t is bounded by

    (Σ_{ν_n<t} R_n)/(ΣR_n) ≪ [h t Σ(R_n+2C_n)]^(1/2)/(hK) ≪ ω^(−1/2).

Discard O(ω^(−1/4)) of the p to make the inner bad fraction O(ω^(−1/4)), for the two parities simultaneously. If the requested threshold is bounded, choose in this proof a slower loss min(ω,√K) so that the pre-pruning matching size still tends to infinity. In any matching, forget which bank an index occupied. Each numeric index has degree at most two across the resulting loop-free graph, possibly with two opposite parallel edges. Its edge-conflict graph has maximum degree two. A greedy independent set retains at least a third of the edges, now disjoint across *both* index roles. Deleting the supplied prime and edges touching either supplied index costs at most three further edges. This proves the multiplicity bound for almost all truncated offsets. All restrictions are simultaneous for each chosen p.

## Passing back to the original offsets

The complete equality classification shows that, writing L=log Y/log φ, each parity of S(Y) contains (2/9)L²+O(L) shifts. Indexed labels differ from distinct shifts by O(L), even uniformly for subsets because every fiber has at most two and only O(L) fibers collide. Thus |S(H)|/|S(2m)|=(log h/log(2m))²+O(1/K), including each parity separately. Truncating loses exactly the stated possible portion of the original domain. The uniformity in h holds because it remains between a fixed positive power of M and M. Taking h=M^(1−o(1)) proves the density-one conclusion. This is an analytic result on true primes using a common explicit type of perturbation, not a Lean verdict on unperturbed A154258.
