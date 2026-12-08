# Many actual prime summands with pairwise disjoint Fibonacci indices

This statement concerns Sun's original prime representations. It uses a given **prime** representation as input. It does not replace the prime by its square. Write K=log X, take H=H(X) with 10≤H≤X, and put L=log H. Suppose L²/K→∞. Let S(H) be the distinct numbers u=F_i+F_j²≤H, i,j≥2, at least one Fibonacci number odd.

For every ω(X)→∞, for all but a vanishing fraction of primes X<p≤2X, and for all but a vanishing fraction of u∈S(H), the integer n=p+u has at least

    (log H)²/[ω(X) log X]

representations n=p'+F_s+F_t² with p' a genuine odd prime in (X,2X], the offsets ≤H, and the two Fibonacci indices admissible. Across the whole family the primes p' are distinct, all ordinary indices s are distinct, and all squared indices t are distinct. Every p' is within H of the supplied p. One may in addition require p'≠p and exclude both supplied coordinates s=i, t=j, for *any* representation of u, by discarding at most three members from a matching and using a slower divergent loss if necessary.

In particular, with H=X the number of internally index-disjoint true prime summands is at least log X/ω(X) on almost all these given prime representations. With H=exp((log X)^a), 1/2<a<1, it is (log X)^(2a−1)/ω(X), in a subpower-width interval of primes. For H=X there is also a positive fraction of the ordinary integers n∈(X,3X] each admitting c log X disjoint representations for some fixed c>0. The conclusion for all n remains open.

## Incidences and index collisions

Fix for each u∈S(H) one admissible pair of indices representing it, for example the lexicographically first. Every such pair lies in an O(L) by O(L) index box. Also |S(H)|≍L² uniformly as H grows, by the separated rectangular construction with X replaced by H, restricting i modulo 3 to make F_i odd. For each n let G_n be the simple bipartite graph whose edges are the chosen (i,j) for offsets u∈S(H) with p=n−u a prime in (X,2X]. Set R_n=|E(G_n)|, and let C_n be the number of unordered pairs of distinct incident edges. Every edge of every graph corresponds bijectively to a pair (p,u). Write M for their total number. Then

    M=(π(2X)−π(X))|S(H)| ≍ X L²/K,
    Σ_n C_n ≪ X L³/K².

The first formula follows directly. To prove the second, a shared ordinary index i leaves distinct squared indices j,j'. The two corresponding primes differ by the nonzero integer d=F_j²−F_j'². For shared squared index the difference is d=F_i−F_i'. In either case the uniform Selberg upper bound for a pair of translated prime forms is O(X/K²) times ∏_(q|d,q>2)(1+O(1/q)). For odd d there are no such pairs of large odd primes. Absolute constants do not depend on the two shifts, and all prime intervals stay in the prescribed dyadic range.

For completeness the multiplicative factor is uniformly bounded *on average* over the two indices defining d. Extend them to full intervals of length ≍L within the respective global index bounds (i≤log_α H+O(1), j≤(log_α H)/2+O(1)). Drop any edge eligibility restrictions; for nonzero d the enlarged index box still gives |d|=O(H). At any prime q>5, an equality of Fibonacci values modulo q has at most eight permitted first indices per period π(q) when the other index is fixed; for equal squares allow a sign, giving at most sixteen. Thus the collision fraction is O(1/π(q)+1/L). The proof of the eight bound and the dyadic estimate for small Fibonacci periods are in b932d3b5f1fd36287ae9bb9f4565a4df2720affa. In particular Σ_q(log(2q))^A/[qπ(q)]<∞ for every fixed A, by the same exceptional-prime product estimate.

Split the singular product at T=L². Its part above T is bounded uniformly, since the number of prime divisors there is O(L/log T) for d≠0. Telescope the smaller-prime product in increasing prime order. At a prime q bound its entire preceding product by O((log(2q))^A) via Mertens for a fixed sufficiently large A. The average resulting increment is O((log(2q))^A/q · (1/π(q)+1/L)). The sum of the first terms is bounded, the second terms sum to O((log(2T))^(A+1)/L). The argument allows repeated indices in the small-prime upper bound and removes d=0 before treating the large primes. There are O(L) choices of the shared index and O(L²) choices of the other two, proving the asserted total collision bound.

## Extracting disjoint genuine witnesses

The line graph of G_n has R_n vertices and C_n edges. Its independence number is the matching number ν_n of G_n. A uniformly random vertex ordering, retaining vertices preceding all their neighbors, gives an independent set of expected size Σ_v1/(1+deg(v)); Cauchy–Schwarz gives ν_n≥R_n²/(R_n+2C_n) for R_n>0. No random number-theory hypothesis is used here.

For the n with ν_n<t, bound R_n≤√(t(R_n+2C_n)) and sum. Since all n are in (X,3X] and Σ C_n≪M L/K≪M,

    (1/M) Σ_(ν_n<t) R_n ≪ sqrt(t K)/L.

The left side is exactly the fraction of all supplied (p,u) whose n lacks a matching of size t. Take t=L²/(ωK). This fraction tends to zero, and Markov gives the two separate density-one quantifiers over p then u. The arbitrariness of the loss handles the integer constants and removing the supplied prime/indices. In the short-range case L=o(K), the incidental stronger estimate 2Σ C_n/M=O(L/K) shows that a uniformly chosen supplied edge from the fixed canonical representations has no other prime edge sharing either coordinate with probability tending to one.

## Positive density for ordinary integers

For H=X the ordinary second moment satisfies Σ R_n²≪XK². Indeed unequal edges use distinct offsets by the canonical choice. Extend both index pairs to the full individual index bounds when averaging their singular factor. The congruence of the two sums modulo q has at most eight classes per Fibonacci period for the first ordinary index on fixing the three others. Its small-prime collision bound is O(1/π(q)+1/K). For unequal offsets d≠0, its magnitude is O(X), so the same split and telescoping argument applies. There are O(K⁴) pairs and each prime-pair upper bound has the factor X/K²; diagonal edges contribute M≍XK. With ΣR_n≍XK this gives, by Cauchy–Schwarz, at least c₁X integers with R_n≥c₂K. Since Σ C_n≪XK, discarding the n with C_n>C₃K removes fewer than half these integers when C₃ is large. On each remaining n the matching bound gives ν_n≥c₄K. An index interval has O(K) entries, so this matching order is maximal up to constants.

The underlying prime-pair upper bound is the classical Brun/Selberg sieve estimate, for example the upper-bound sieve in H. Halberstam and H.-E. Richert, *Sieve Methods*. See also T. Tao, 254A notes 4, combinatorial sieve for pairs of linear forms, and the earlier worker first/second-moment paper. Earlier positive-density results counting prime summands do not impose disjointness of both families of Fibonacci indices. This proof is a mathematical result, not a Lean verdict on the unrestricted target.
