# An integer Sidon sequence with cubic growth and almost all triple sums uniquely represented

For every η>0 there exists one infinite set A of positive integers and constants c,C>0 with the following properties for all sufficiently large N. Representations disregard permutations of equal-sign summands, allow repetitions, and a signed representation u+v−w is proper when w differs from both u and v.

1. A is an ordinary Sidon set (all two-sums are unique), and cN^{1/3}≤|A∩[1,N]|≤CN^{1/3}.
2. Each integer t has finitely many ordinary three-sum representations and finitely many proper signed representations in the *whole infinite set*. Each count is O(log(3+|t|)/log log(4+|t|)).
3. At least a fraction 1−η of the unordered triples of distinct sites in A∩[1,N] have their ordinary sum represented uniquely in A. The same triples can be required to have globally unique proper signed values for each of the three choices of negative site. The fraction statement extends to all unordered triples by absorbing the O(|A∩[1,N]|²) repeated-site inputs. The ordinary and proper signed families can even be compared together: each has a set of positive lower density of positive outputs with just one representation in the combined family.
4. Every unmarked scaling limit at unbounded scales has nonzero cubic origin mass and is dominated by a multiple of a zoom of the singular measure constructed in ExactDimensionStationaryCubicMeasure.md. It is carried by a set of dimension 2/3, has finite 2/3-Riesz energy on compact positive shells, and has bounded signed triple convolution densities. For every fixed K>0 the fraction of x∈[X,2X] whose interval (x,x+Kx^{2/3}] contains a site is O_K(X^{-1/9}(1+log X)^{17}).

Only the fraction of exceptional triples can be made arbitrarily small. The construction gives an approximate order-three example and does not establish the exact B₃ property required in Erdős 41.

## The integer weights

Use the endpoint measure μ from ExactDimensionStationaryCubicMeasure.md and put w_n=μ([n,n+1)) for positive integers n. Its positive large shells [3R,4R], R=4096^j, j≥0, have total mass R^{1/3}. All smaller shells fit inside [0,1), so omitting that cell has bounded cost. Consequently W(N)=Σ_{1≤n≤N}w_n is comparable to N^{1/3} for large N. In a nonempty integer cell of the R shell,

    w_n ≤ C R^{-1/3}(1+j)^{-17},       Σ_{n≤4R+1} w_n ≤ C R^{1/3}.

The first follows by applying the shell probability's small-interval estimate to length 1/R. Cell boundaries have zero mass and rounding changes the integer representative by less than one.

For all choices of three unit signs, each weighted equation ±a±b±c=t satisfies

    Σ w_a w_b w_c ≤ C

uniformly in the integer t, with all variables positive, even without requiring them distinct. The three underlying μ cells in such an equation have signed real output in [t−3,t+3]; the corresponding cell boxes are disjoint up to null sets, and the signed convolution is globally bounded. Also, for fixed nonzero integer coefficients u,v,

    Σ_{ua+vb=t} w_a w_b ≤ C

uniformly in t. Group by whichever variable belongs to the largest shell R (sum both choices when tied). For each value of the smaller variable there is at most one value of the designated larger variable. Their weighted contribution in this largest shell is at most C(1+j)^{-17}. Sum over j≥0. Equations with one unknown cost at most sup w_n≤C. These estimates apply on the infinite row.

## A general second-moment estimate

Choose the integer sites independently with p_n=θw_n where 0<θ≤1 is sufficiently small and fixed. An edge is a finite set of distinct sites required to have been selected. A collection of labelled edges of bounded size may give the same support boundedly many times. For its count Z write EZ=Σ_e ∏_{v∈e}p_v. If for every nonempty forced set D occurring in an edge the remaining weighted completion sum is at most B, i.e.

    Σ_{f⊇D} ∏_{v∈f outside D} p_v ≤ B,

then Var(Z)≤C B EZ. Events on disjoint edges are independent. For a fixed e, divide intersecting f according to f∩e=D≠∅, condition on the sites of e being selected, and sum over ≤2^{|e|} choices. This proves the bound for finite families; for countable families with finite expectation, apply to finite truncations with the same estimates and pass by monotone convergence of counts and their squares. A fixed list of overlap-pattern types only changes absolute constants.

## Enforcing exact Sidonicity without losing cubic mass

A nontrivial two-sum collision is either a four-distinct-site equation a+b=c+d or a three-distinct-site progression a+b=2c. Let Z_N count these within [1,N] in the raw random set. Anchor one site first and use the uniform signed three-site or weighted two-site estimates. Then

    EZ_N ≤ C (θ³+θ⁴) W(N).

If any nonempty subset of the sites is forced, the unfixed variables satisfy one of the same signed triple equations, a nonzero-coefficient pair equation, or a single equation. With all sites fixed completion costs at most a fixed constant. Thus Var(Z_N)≤C EZ_N, uniformly for θ≤1. The raw site count has mean θ W(N) and variance ≤θ W(N).

At dyadic N, the probability that either normalized variable differs from its expectation by more than any fixed positive multiple of N^{1/3} is O(N^{-1/3}), summable on that subsequence. Borel–Cantelli, with a countable sequence of tolerances, gives almost sure deviations o(N^{1/3}) there. Delete from the raw set the largest site of every raw two-sum collision. The result is Sidon, and the number of deleted sites through N is at most Z_N, as each such collision is itself entirely in that prefix. Taking θ sufficiently small and comparing intermediate N to neighboring dyadic values proves

    c₀ θ N^{1/3} ≤ |A∩[1,N]| ≤ C₀ θ N^{1/3}

eventually, where c₀,C₀ are independent of sufficiently small θ. All subsequent estimates compare to this same deterministic lower bound.

## Global representation counts

For each t the expected number of raw unordered ordinary triples of value t, or proper signed ones, is bounded by a constant independent of t. For three distinct sites this is the three-weight bound. For a repeated positive input use the two-weight nonzero-coefficient equation; a single site in an ordinary triple costs at most one. No cancelling diagonals are allowed on the signed side. Independence and the union bound show that the probability of k pairwise vertex-disjoint representations is at most C^k/k!: expand the kth power of the sum of individual representation probabilities and use disjointness. In particular each fixed output has finite count almost surely, by finite expectation and countability.

Choose k(t) a sufficiently large multiple of log(3+|t|)/log log(4+|t|). The factorial tail is summable over t, by the elementary factorial bound k!≥(k/e)^k. In a Sidon row two different ordinary triples giving one t cannot share any site. For a proper signed t, fixing a positive site leaves a nonzero ordered difference and hence at most one possible residual pair, and fixing the negative site leaves at most one positive unordered pair. Thus each site lies in at most two distinct proper representations of that t. Greedy matching extracts at least a fixed fraction of all such representations. Disjoint families in A also occur in the raw sample. Borel–Cantelli and the finitely many exceptional outputs establish the claimed pointwise bounds for both types.

## Global near uniqueness in every sufficiently large prefix

Count base triples of *three distinct* sites through N. A competitor is a different representation anywhere in the infinite set, of the same ordinary sum or the same designated proper signed value. There are finitely many equality/overlap patterns, including repeated sites in the competitor. For the signed type, any shared site in the same role already forces equality of the representations in a Sidon row (fixing a positive site leaves a nonzero difference; fixing a negative site leaves a pair sum). For the ordinary type any shared site does the same. Discard such putative collisions when bounding the number that survive in A. In all remaining nontrivial patterns every variable in the collected integer equation has a nonzero coefficient: cross-role overlaps in the signed case reinforce each other. With no new sites, an identically zero collected equation would give exactly the same signed multiset, already excluded.

Count occurrences of the remaining patterns in the raw sample, without enforcing Sidonicity there. Each copy has three designated bounded base sites. If all three competing sites are distinct and new, the expectation is at most C θ^6 W(N)^3 by summing over the three bounded sites and using the uniform unit-sign triple bound on the other side. If there are k=1 or 2 new sites, conditioning on the three base sites leaves at most two unconstrained site variables with nonzero coefficients. Their weighted sum is ≤C, so the estimate becomes C θ^{3+k} W(N)^3. With no new sites the three bounded variables satisfy a nontrivial linear equation; sum over two freely and determine the third, giving O(W(N)^2). Thus for the sum Y_N of all the bad-pattern counts,

    EY_N ≤ C (θ⁴+θ⁵+θ⁶) N + O(N^{2/3}).

For each pattern at least one site forced gives a completion bound O(1+N^{2/3}). In the six-distinct case specify at most two free bounded base sites until at most three variables remain; such bounded choices always suffice because the competitor has at most three sites. Any remaining equation on three variables has all coefficients of absolute value one. For the overlap patterns there are at most two new sites, and after any nonempty forcing at most four unfixed sites total. Specify up to two free bounded sites until at most two variables remain and use the nonzero-coefficient pair estimate. A forced set may contain huge exterior competitors; the estimates are uniform in their actual values. There is a sharper estimate on the mean for patterns with one or two added sites. Each corresponding one- or two-weight sum tends to zero as the absolute target tends to infinity: truncate the largest-shell series and use that each finite truncation has finite output support. In these patterns the target is a nonzero linear form in the three bounded base sites, with all its coefficients nonzero. For a fixed target bound T there are weighted O_T(W(N)^2) choices on this bounded output range by solving for the third variable. On the rest the new-site completion bound is o_T(1), uniformly. Let N grow and then T grow. Thus these overlap patterns contribute o_θ(N) at each fixed θ, and EY_N≤C θ⁶N+o_θ(N). The zero-new-site terms were already o(N).

Consequently Var(Y_N)=O(N^{5/3}). A second dyadic Chebyshev and Borel–Cantelli argument gives almost surely Y_N≤C' θ⁶ N+o_θ(N) for all large N, extending the upper bound between dyadic horizons by monotonicity.

The bound also includes comparisons between an ordinary sum and a proper signed value. Among three distinct base sites at most one coefficient can cancel in such a mixed equality: cancelling two shared positive sites would equate a remaining positive site to the negative of a positive site. Any cancelled coordinate belongs to the bounded base triple. At least one coefficient of that triple survives, since three cancellations are impossible. Condition on the full base for the mean. For a forced nonempty subset in a pattern with at most two new sites, pay for the free zero-coefficient bounded site first if it exists, then pay for any further bounded sites needed to leave at most two nonzero unknowns. This uses at most two bounded factors: there are at most four free sites in total, and at most two unbounded ones. If only one or two free sites remain and one coefficient vanishes, pay for that bounded site and the remaining nonzero equation costs O(1). In the case with no new sites sum freely over at most two bounded sites and solve for a site with nonzero coefficient. The six-distinct and small/large target arguments are unchanged. Only a finite number of patterns is added.

Each bad initial triple in the retained Sidon row has at least one such raw occurrence. Compare to binom(|A∩[1,N]|,3)≥c'θ³ N. One may take θ a sufficiently small absolute multiple of min(1,η^{1/3}), since the exceptional fraction is at most C θ³+o_θ(1). After taking θ sufficiently small for η, the exceptional fraction is below η simultaneously for the ordinary sum and all three signed choices, with room for the O(|A∩[1,N]|²) repeated initial triples. Different good triples give different ordinary sums in [1,3N]. For positive proper signed outputs always subtract the smallest site, which yields a positive value at most 2N. Global uniqueness forces distinct such positive outputs for distinct good triples. With the mixed comparisons included, each such output is unique even among the combined ordinary and proper signed families. The two corresponding sets of outputs are disjoint and each has positive lower density.

## Which tangent properties survive discretization?

At R=4096^j the normalized raw counting measures converge vaguely almost surely to θμ. Expectations converge by the cell Riemann approximation, the finite omitted origin-cell mass after normalization, and the exact 4096-scale periodicity. For any compactly supported continuous test the variance is O(R^{-1/3}), summable along these scales. Use a countable dense test family and the raw compact counting bound to obtain simultaneous vague convergence. Every zoom at another scale has, after subsequence, a phase converging in [1,4096] relative to these scales. Any tangent of the retained A is therefore dominated by θ times the corresponding zoom of μ. Its origin lower mass follows from the positive cubic bound by the compact closed-interval limit inequality. Domination transfers singularity, absence of mass on sets of dimension below 2/3, finite compact-shell endpoint energy and the signed convolution bounds. Its support is carried by the countable union of 2/3-dimensional shell sets and zero.

Finally at spatial scale X comparable to a selected shell R, the possible sites lie within distance one of RF. A radius O_K(X^{2/3}) neighborhood of these sites is covered by O_K(R^{2/9}(1+log R)^{17}) intervals of length O_K(R^{2/3}), using the endpoint tree at relative mesh comparable to R^{-1/3}. Only O(1) shells can meet the enlarged interval [X,2X] for sufficiently large X. Dividing by X proves the stated power-saving local occupancy bound. This is much stronger than the bare vanishing of logarithmic mean occupation for true B₃ sets, yet the integer construction gives three-sum uniqueness only outside a small exceptional fraction.
