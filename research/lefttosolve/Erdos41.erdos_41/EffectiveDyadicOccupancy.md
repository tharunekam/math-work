# A finite effective bound for logarithmically typical forward gaps

Let A be any finite or infinite ordinary B₃ subset of the nonnegative integers. All constants and horizons below are independent of A. This theorem quantifies the stationary local-count conclusion of StationaryTangentsAndTypicalForwardGaps.md by an argument entirely on integer rows. It bounds how often a dyadic shell can have a substantial amount of mass spread across bins, and bounds all sufficiently short local-count tests simultaneously. No regularity or lower cubic mass of the parent is assumed.

## Explicit integer horizons

Choose 0<δ,θ≤1. Set s=ceil(64/δ²), k₀=0 and, for 0≤i<s, use the following integer recurrence:

    r_i = k_i + ceil(log₂(32/δ²))
    B_i = ceil(8 s r_i / θ)
    t_i = r_i+B_i
    k_(i+1) = t_i+4 + ceil(48 · 2^(t_i/3) / (θδ³)).

Write K=k_s and L₀=ceil(16(s+1)(K+1)/θ). For an index j≥0 set R=2^j. Divide the half-open shell [R,2R) into 2^K equal half-open subintervals C and define

    M_(j,K) = Σ_C min(R^(−1/3) · |A∩C|, 2^(−K)).

For every interval of L≥L₀ consecutive nonnegative indices j one has

    #{j : M_(j,K)≥δ} < θ L.                                            (1)

For each shell below the threshold, the cells exceeding their cap have combined length at most δR and contain all but δR^(1/3) of its sites. Indeed every over-cap cell contributes its full normalized length to M, and every other cell contributes its full normalized count. Thus (1) gives the same relative resolution for concentrated covers across all but θL shells.

Increasing K decreases M_(j,K), since the two child caps sum to the parent cap. One may therefore use any finer resolution as well. The recurrence is large but finite for every δ,θ. Its proof uses a sum bounded independently of the width or location of the original row.

## Integer capacity at one output resolution

For integer b≥0 let H=2^b. If j ranges over any set of indices ≥b, all triples with y,z∈A∩[2^j,2^(j+1)), y≠z, and a∈A strictly below that shell, have distinct signed outputs a+y−z across the entire family. In fact a+y−z=a'+y'−z' gives a+y+z'=a'+y'+z. Three-sum uniqueness yields equality of multisets, forcing z=z' since z differs from a,y. Of the remaining two positive sites, a is the smaller on each side, so the triples agree. Each pair y,z occurs in a unique j. Thus the triples with |a+y−z|≤2H number at most 4H+1≤5H. Their weights can be arbitrarily reduced in [0,1] without increasing this bound.

For comparison, there is an immediate endpoint pair count if a single lower prefix is available. The signed values a+(y−z) with a∈A∩[0,H], H<z<y, y−z≤H are distinct positive integers at most 2H. Hence the number of such tail pairs over *all* distant input shells is at most 2H/A(H) when A(H)>0. Under A(H)≥cH^(1/3) this recovers the familiar H^(2/3) native-gap budget with explicit constant. In (1), the many output resolutions needed for each input shell are obtained using correlations of its own more evenly spread sites.

## Pair correlations on a range of resolutions

Call a shell good when M_(j,K)≥δ. In a good shell attach weights in [0,1] to its sites so that, after division by R^(1/3), the total in each level-K bin is precisely its capped value. This is possible by retaining sites up to the cap and fractionally retaining the final site if needed. Let m=M_(j,K), so δ≤m≤1. In normalized coordinates [1,2), for k≤K distribute each level-k bin's retained mass uniformly through that bin, giving a density f_k; extend f_k by zero outside [1,2). Then 0≤f_k≤1, ∫f_k=m, and

    ||f_p−f_k||₂² = ||f_p||₂²−||f_k||₂²    for k≤p,     ||f_K||₂²≤m.

The first equality follows by averaging f_p on each level-k bin. At least one of the s intervals [k_i,k_(i+1)] has endpoint squared-norm increment at most m/s≤m³/64. On this entire interval ||f_p−f_(k_i)||₂≤m^(3/2)/8.

For 0≤u≤δ² 2^(−k_i)/16 the autocorrelation ∫f_(k_i)(v)f_(k_i)(v+u)dv is at least m²−δ²/16. Indeed ||f_(k_i)||₂²≥m². Except for intervals of total length at most 2^k_i u at the right edges of its cells, translation stays in the same cell; the loss per unit length is at most one. Replacing both factors by f_p loses at most 2 sqrt(m)||f_p−f_(k_i)||₂≤m²/4. Thus

    ∫ f_p(v) f_p(v+u) dv ≥ δ²/2.                                        (2)

Write h=R2^(−p). For u=a/R the actual weighted count of ordered sites y,z in the shell with |a+y−z|≤2h is at least (δ²/2)R^(2/3)2^(−p). To see this, expand the integral over ordered input sites. A nonzero overlap requires the two corresponding cells to be within 2h of the given shift. The contribution of one weighted pair is at most R^(−2/3)2^p times its weight, since the overlap length of two normalized cells is at most 2^(−p).

## Earlier occupied shells supply the positive addends

Suppose, contrary to (1), that a window of L indices contains a set G of at least θL good indices. For a fixed i, a good j missing every good predecessor in [j−r_i−B_i,j−r_i] lies at most r_i−1 positions after the first good index following a complementary gap of length at least B_i. This includes the initial gap before G. Internal gaps of that length number at most L/B_i and are disjoint. At most r_i(1+L/B_i) indices j fail this test. Discard the failures over all i, and discard indices j<K. Since Σr_i≤sK, Σ r_i/B_i≤θ/8 and L≥L₀, at least θL/2 good indices remain.

For each remaining j choose its interval i from (2) and a good predecessor ℓ in the stipulated range, writing d=j−ℓ ∈[r_i,t_i]. That earlier shell supplies at least δ R^(1/3)2^(−t_i/3) distinct addends a. Every such a satisfies

    R2^(−t_i) ≤ a < R2^(1−r_i) ≤ (δ²/16)R2^(−k_i).

For every integer p from t_i+4 through k_(i+1), (2) therefore applies. The smallest possible a exceeds 2h, so a contributing y,z must be distinct; both exceed a. Multiplying the pair count by the number of earlier addends gives at least

    (δ³/2) · 2^(−t_i/3) · 2^(j−p)

weighted triples. Divide by 2^(j−p). The number of fine levels in this interval, from the defining recurrence, makes the sum of these normalized lower bounds at least 24/θ for this single j.

For a fixed absolute output level b=j−p, each j determines its unique p and its triples are disjoint from those of the other shells. The integer capacity above bounds the total normalized contribution by 5. All b are nonnegative and range over at most L+K integers. The upper bound is thus 5(L+K), while the surviving good indices alone give at least 12L. Since L>K this is a contradiction, proving (1).

## Uniform forward-window consequences

Fix β>0. In normalized coordinates s∈[1,2), consider all locations at which *some* 0<u≤2^(−K) satisfies

    R^(−1/3) |A∩[Rs,R(s+u)]| ≥ βu.

The length of this set is at most

    2^(−K) + (2+10/β) M_(j,K).                                          (3)

The final level-K cell accounts for all intervals leaving the shell. Each cell whose original mass exceeds its cap, together with its immediately preceding cell, costs at most twice its retained mass in length. All remaining tested intervals see the same integer masses as the retained measure. The one-sided maximal inequality for a positive finite measure bounds the length of starting locations with average ≥β by 10 times its total mass divided by β. This follows by doubling tested intervals into centered intervals and using the disjoint-interval fivefold covering estimate. Boundary starting points do not affect lengths.

With the displayed explicit K,L₀, the mean over any L≥L₀ shells of this exceptional length is at most θ+2^(−K)+(2+10/β)δ. This holds simultaneously at every tested forward width. In particular, for a prescribed D>0 take a physical interval [x,x+D x^(2/3)] on a shell. Its normalized length is at most 2^(2/3)D R^(−1/3). When it contains a site, its normalized mass is at least β times its length with β=2^(−2/3)/D. The condition u≤2^(−K) holds for j≥3K+ceil(3 log₂(max(1,2D))). Discarding these early shells costs at most their count divided by L, and logarithmic length ds/s is at most Lebesgue length ds. Thus the theorem gives an explicit, if very large, uniform horizon for any prescribed error in critical-spacing occupancy. For other positive h(x)=o(x), only the elementary threshold that h(Rs)/R≤2^(−K) changes.

## A rate in terms of the scale-window length

For every D>0 the fraction of forward-hit locations with a site in (x,x+D x^(2/3)] in an arbitrary logarithmic window of length L is

    O(min(1, (1+D)/sqrt(1+log* L))),

with an absolute implied constant uniform also in D and the initial location. Here log* is the number of iterated base-two logarithms required to reach at most 1 (set it to zero for L≤1). To invert the explicit recurrence, choose θ=ε and δ=ε/(4+20/β) with β=2^(−2/3)/D, for 0<ε≤1/2. Then s=O((1+D)²ε^(−2)) with an absolute constant. With M a sufficiently large fixed polynomial in s, 1/θ, 1/δ, and 1+D, one has

    M+k_(i+1) ≤ 2^(2^(M+k_i)).

Indeed t_i is at most a constant multiple of (1+s/θ)(k_i+1+log₂(1/δ)), and the final exponential and polynomial prefactors in the recurrence fit this bound. The same two exponentials absorb the multiplicative prefactors in L₀ and the enlarged minimum horizon required to discard at most 3K+O(1+log(1+D)) initial shells at a cost O(ε). Thus the iterated logarithm of a sufficient horizon is at most 2s+2+log* M≤C(1+D)²ε^(−2) with an absolute C. For large L choose ε=(1+D)(2C/log* L)^(1/2) when this is at most 1/2; the sufficient horizon then has strictly smaller iterated logarithm than L. The upper bound for exceptional logarithmic length is O(εL). In the complementary range the elementary bound by 1 suffices. Passing between complete dyadic shells and an arbitrary real logarithmic window costs at most two partial shells and a fixed normalization factor.

In particular, for a sufficiently small absolute c>0, a positive fraction of every sufficiently long logarithmic window consists of x with no site within c sqrt(log* L) x^(2/3) ahead of x. Every infinite ordinary B₃ sequence a₁<a₂<⋯ therefore has

    limsup_(n→∞) (a_(n+1)−a_n) / (a_n^(2/3) sqrt(log* a_n)) > 0.

For the proof choose such positions x in [exp(L),exp(2L)] for unbounded L and take consecutive sites with a_n≤x<a_(n+1). Nonempty A is unbounded in this application, so n→∞. The resulting gap is at least c sqrt(log* L) x^(2/3), and log* a_n≤log*(exp(2L))≤log* L+O(1). Since the three-sum count gives a_n≳n³, the gap is also ≳n² sqrt(log* n) at infinitely many ranks. This spike statement allows the long gaps to occur at a sparse set of ranks.

This inequality does not exclude cubic cumulative lower counts. It forces any such parent to allocate its sites mainly to bins above their retained mass caps, for most shells in every sufficiently long scale window.

The companion checker exhausts 143,290 finite predecessor-gap tests and independently verifies exact occupied-bin martingale identities, overlap-to-integer-pair bounds, and signed capacities on genuine integer B₃ samples. The asymptotic rate follows from the proved recurrence.
