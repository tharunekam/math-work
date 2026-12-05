# A critical integer row with logarithmically bounded ordinary and signed triple multiplicities

There is one Sidon set A of positive integers with A(X)≍X^(1/3) such that, writing r(t) for the number of unordered ordinary triples with sum t, and s(t) for the number of labelled signed rows ({a,b},c) at a+b−c=t with c distinct from both a and b,

    limsup_(t→∞) r(t) log log t / log t ≤ 2/3,
    limsup_(|t|→∞) s(t) log log |t| / log |t| ≤ 2/3.

Every s(t) is finite, including at small or negative integers. Both counts allow repeated positive summands. A simultaneously has all the exact four-site exclusions and every moving compact-phase signed tangent bound from [IntegerFourSiteSignedModel.md](IntegerFourSiteSignedModel.md) and [MovingPhaseIntegerModel.md](MovingPhaseIntegerModel.md). In particular this is an integer-level approximation to bounded B₃ multiplicity at the critical counting exponent. The upper function still diverges, and true B₃ uniqueness at individual integer labels is a stronger requirement.

## Slightly narrower smoothing

In the integer construction replace the jitter width R_j/(j+1) by R_j^(1−θ), with θ=1/100, over the same lacunary scales R_j=4096ʲ and intensities c n_j=c R_j^(1/3). Site probabilities now obey p_a≤C R_j^(−2/3+θ). The relative jitter width still tends to zero and its absolute width still grows. The expectation bounds, compact-phase test, and uniform Fourier concentration in those two notes are unchanged. In the near-scale four-site variance proof, retain δ=1/28. With s≤7 sites each probability bound loses at most an extra factor R_j^θ; the old variance exponent 1/2 therefore rises to at most 1/2+7/100<2/3. The Chebyshev series still converges. All conclusions of the previous construction continue to hold.

Write B for the independent candidate sites before deletion. All the extra deletions below remove only o(n_j) sites in each shell almost surely, so the critical lower growth and domination of all tangent measures persist.

## Bounded expected occupancy at every lattice label

There is an absolute M<∞, independent of t∈ℤ, such that the expected number of three-distinct-vertex ordinary candidate triples at t is ≤M, and the same is true for the uncancelled signed rows. Only candidate triples on distinct sites are counted in this step. For fixed shell indices j≥k≥l, Fourier inversion gives the upper bound Cc³ (R_l²/(R_jR_k))^α ≤ Cc³ 4096^(−α(j−l)), α=γ−1/3>0, exactly as for (1) of the four-site construction. The bound is uniform in the interval center t, since taking the absolute value of the Fourier integral discards the translation phase.

For the necessary support restriction use the separation established in [CriticalSignedConvolutionModel.md](CriticalSignedConvolutionModel.md). An unsmoothed signed or ordinary triple with largest shell j and smallest l has absolute output between R_l and 9R_j. Its rounding and jitter change that output by at most 3R_j^(1−θ)+3. Hence if l>(1−θ)j+C₀ for a fixed sufficiently large constant, an exact candidate value t has R_l/2≤|t|≤10R_j, after increasing the finite starting index if needed. For a fixed offset b=j−l and fixed nonzero t this permits at most b+C₁ choices for j, and then at most b+1 for k. It permits none for t=0. In the other case, θj≤b+C₀, so there are at most O_θ(b+1) choices for j irrespective of t. Summing the geometric series with its quadratic counting factor proves the uniform bound M. Tonelli already gives finiteness almost surely for the proper signed candidate count at each individual t.

## Collisions between intersecting signed rows

After the four-site exclusions the row is Sidon. In an uncancelled three-distinct signed fibre at fixed t, a given site participates at most once as a negative vertex, by uniqueness of pair sums. It participates at most once as a positive vertex x, since the other two then realize the fixed nonzero ordered difference t−x, unique in a Sidon set. If t=x there is no such uncancelled row. Different rows therefore share sites only with opposite roles. Two distinct rows cannot share two sites: cancellation of the comparison equality would give a nontrivial triple equality on at most four sites. Equality as multisets in the comparison would force the two signed rows to be identical by noncancellation. Thus a linked pair of different rows has the form

    a+b−c=t,    c+d−e=t,

on five distinct sites, allowing a relabeling of the positive pairs. We will make the number of rows in any fibre which must be removed to obtain disjoint supports uniformly bounded.

Let p_x be the candidate probabilities, zero off their support. Put β=1/3−θ. For either the sum or the difference of two candidate-site weights one has uniformly

    Σ_(x+y=u) p_x p_y ≤ C(1+|u|)^(−β),
    Σ_(x−y=u) p_x p_y ≤ C(1+|u|)^(−β).                              (1)

Indeed the larger of the two nonnegative sites has size at least |u|/2. Split by its shell j. There is at most one matching larger site for a prescribed smaller one and chosen orientation. The larger site has weight O(R_j^(−2/3+θ)), and the sum of all possible smaller-site weights is O(R_j^(1/3)). Sum O(R_j^(−β)) over j with R_j≥c'|u|. This also covers u=0.

Independence on five distinct sites and (1) bound the expected number of candidate linked pairs at t by

    C Σ_(c≥0) p_c (1+|t+c|)^(−β)(1+|t−c|)^(−β)
       ≤ C'(1+|t|)^(−1/3+3θ).                                      (2)

To check the second inequality put T=|t|≥2. Sites c<T/2 have mass O(T^(1/3)) and both factors are O(T^(−β)). When c>2T both factors are O(c^(−β)), and the geometric shells give O(T^(1/3−2β)). For T/2≤c≤2T, one factor is O(T^(−β)); use p_c≤C T^(−2/3+θ) and sum (1+|T−c|)^(−β) over at most 2T sites. This costs O(T^(−1/3+3θ)). The finitely many small T are covered by splitting the large c tail as before. When applying independence only distinct sites are needed; enlarging the deterministic convolution sums to allow repetitions gives an upper bound.

For each t, consider configurations consisting of three such linked pairs with pairwise disjoint five-site supports. Their expected number in B is at most the cube of (2), since the three occurrence probabilities multiply before dropping the disjointness condition. Delete the largest vertex of every such configuration. If this vertex lies in shell j then |t|≤10R_j. The expected number of deletions in that shell is at most

    C Σ_(|t|≤10R_j) (1+|t|)^(−1+9θ) ≤ C' R_j^(9θ).

Because 9θ=0.09<1/3, the ratios to n_j are summable. These deletions cost o(n_j) almost surely by Markov and Borel–Cantelli.

In the surviving three-distinct signed fibre choose a maximal collection of mutually vertex-disjoint linked pairs. Its size is at most two. Their union contains at most ten integer sites, and each site belongs to at most two signed rows. Removing at most twenty rows meeting these sites leaves a completely disjoint family: any remaining intersection would give an additional linked pair disjoint from the chosen supports. This reduction holds simultaneously for every integer t.

## Removing disjoint crowded representations

Fix M≥1 larger than both uniform expected proper-row counts above. For each integer t, put L=2+|t| and define k(t) to be the least positive integer k with

    M^k/k! ≤ L^(−2/3) (1+log L)^(−4).

Stirling's formula gives k(t)=(2/3+o(1))log|t|/log log|t|. For either the ordinary or signed fibre, the expected number of collections of k(t) candidate rows having pairwise disjoint supports is ≤M^k/k!. To see this, independence gives the product of row probabilities for each disjoint collection. Dropping disjointness and counting all ordered lists before dividing by k! gives the bound.

Delete the largest vertex of each such collection, in each fibre and for both sign patterns. A collection whose largest vertex is in shell j has |t|≤10R_j. Its shell's expected deletion cost is at most

    2 Σ_(|t|≤10R_j) (2+|t|)^(−2/3)(1+log(2+|t|))^(−4)
        ≤ C n_j/(1+j)^4.

For example split the sum at √R_j and use the log bound on the upper part. Again the normalized series converges, and the almost-sure cost is o(n_j). All deletions are defined on the original candidate configurations; no independence after deletion is assumed.

In a Sidon row, different ordinary triples at the same sum have disjoint supports, since cancelling a shared site would identify their remaining ordered-as-multiset pairs. Thus at most k(t)−1 proper ordinary rows survive. For signed proper rows the preceding twenty-row removal shows that at most k(t)+19 survive. At any label at most one additional row with a repeated positive summand can survive in either count, since two such distinct representations give a nontrivial comparison equality on at most four sites. This proves both bounds and preserves the earlier exact inequalities at small t up to their finite exceptions.
