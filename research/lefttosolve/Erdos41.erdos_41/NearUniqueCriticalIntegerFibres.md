# Critical integer rows with almost all ordinary and signed triples uniquely represented

For every ε>0 there exists a single infinite Sidon row A⊂ℕ with A(X)≍_ε X^(1/3), all exact four-site B₃ exclusions, all moving compact-phase continuum caps, and both logarithmic lattice multiplicity bounds in [AlmostBoundedIntegerTripleFibres.md](AlmostBoundedIntegerTripleFibres.md), for which the following holds. At **every sufficiently large T**, a fraction at least 1−ε of all ordinary unordered triples with sum at most T lie at uniquely represented labels. The identical conclusion holds for all uncancelled signed rows ({a,b},c) with |a+b−c|≤T, including all competitors throughout the infinite row. Both counts allow repeated positive summands.

In fact, for the small shell intensity parameter c from the cited construction and some absolute λ=Cc³, simultaneously for every positive integer k,

    limsup T^(−1) Σ_(0≤t≤T) (r(t)−k+1)₊ ≤ λ^k/k!,
    limsup (2T+1)^(−1) Σ_(|t|≤T) (s(t)−k+1)₊ ≤ λ^k/k!.             (1)

Here r and s are the actual ordinary and uncancelled signed multiplicities. The cubic lower-density constant may decrease with ε.

## Concentration for matching counts

In the independent candidate process of the cited paper let M_t be the largest number of proper three-distinct rows representing t whose supports are mutually disjoint, taking either sign pattern. Its proof gives λ=Cc³ as a uniform upper bound for the expected number of proper rows at each t. Independence on disjoint supports bounds the expected number of k-fold disjoint collections by λ^k/k!. This also bounds E(M_t−k+1)₊, because (m−k+1)₊≤binom(m,k). The argument remains valid if all candidate vertices are truncated to any finite interval.

For outputs [0,T] or [−T,T], first truncate the vertices to [0,T^d], with d=11/10. Let F_T sum the corresponding excesses of the truncated matching numbers. Flipping one site's inclusion changes a single M_t by at most one, since a matching uses that site at most once. With V remaining candidate vertices, there are at most 3(V+1)² affected labels: all require a row through the flipped site. Hence the same bound holds on the change of F_T.

Under independent resampling of one Bernoulli site, its value changes with probability ≤2p_a, independently of the remaining count V. Expansion into factorial moments gives E(V+1)^4=O((1+Σp_a)^4). Efron–Stein and Σ_(a≤T^d)p_a=O(1+cT^(d/3)) now give

    Var F_T = O((1+cT^(d/3))^5) = O(T^(11/6)).

Chebyshev and Borel–Cantelli imply (F_T−E F_T)/T→0 almost surely on every fixed geometric progression of integer endpoints. Countably many progressions with ratios tending to one and countably many k suffice.

## Remote vertices in a signed fibre

All ordinary vertices lie below the positive output cutoff. For signed rows with |t|≤T having a vertex larger than T^d, the top shell index j satisfies R_j≥T^d/4. In the scale-separation case of the cited bounded-occupancy proof the bottom shell l satisfies R_l≤2T, so b=j−l≥(1−1/d)j−C. In its complementary jitter-error case b≥θj−C with θ=1/100. In either event b≥ηj−C for η=min(θ,1−1/d)>0. The bound for a given shell triple and fixed label is Cc³ 4096^(−αb), α>0. Summing over b, the at most b+1 intermediate indices and j≥log_4096(T^d/4) bounds the expected number of remote rows per label by

    O(c³ (1+log T)^2 T^(−αηd)).

This is uniform in t. After summing over all |t|≤T and dividing by T the upper bound is summable along every geometric progression. Markov and Borel–Cantelli give only o(T) such rows in total almost surely. Deleting them can decrease the sum of matching excesses by at most their number. Monotonicity of the full cumulative counts and the countable set of geometric ratios tending to one prove the claimed limits for unrestricted matching counts.

## Actual labels

For the final Sidon row, all proper ordinary representatives at one label are disjoint. The number of ordinary repeated-positive rows under the cutoff is O(A(T)²)=O(T^(2/3)). For a signed row 2a−b on the lacunary shells its maximum vertex is O(1+|2a−b|): in one late shell its vertices lie in [2R_j−1,3.1R_j], and across distinct shells the larger dominates twice the smaller. Thus repeated-positive signed rows under the absolute-output cutoff cost only O(T^(2/3)) too.

The proper signed fibre has at most M_t+20 rows after the linked-pair alteration of the cited note. It has at most M_t unless the original candidates have a linked pair on five distinct sites at that particular t. Its linked-pair estimate bounds the expected number of exceptional |t|≤T by O(T^(2/3+3θ)), where θ=1/100. This is o(T) almost surely on geometric progressions by Markov and Borel–Cantelli, and then at all endpoints by monotonicity. The twenty extra possible rows per such label therefore contribute o(T) in total. The positive-part excess is 1-Lipschitz, so (1) passes to the actual row with all repetitions accounted for.

Finally the total ordinary row count is at least binom(A(T/3)+2,3), and the total proper signed count at least A(T/3)(A(T/3)−1)(A(T/3)−2)/2. The retained lower shell estimates make both at least Kc³T for an absolute K>0 at all sufficiently large T. For v≥2, v≤2(v−1), so the number of rows at nonunique labels is at most twice the excess above one. Use (1) at k=2. The upper limiting bad fraction is at most C'c³ for both patterns; choose c so this is strictly below ε.
