# An infinite integer model with exact four-site exclusion and bounded signed tangent densities

There exists one increasing infinite set A of positive integers with all the following properties.

1. A(X) is bounded above and below by positive multiples of X^(1/3) for every sufficiently large real X.
2. It is a Sidon set. Moreover, every equality of three-term sums involving at most four distinct vertices has the same multiset on the two sides.
3. Every physical tangent, along every sequence R→∞, of R^(−1/3)Σ_(a∈A)δ_(a/R) has signed triple convolution bounded by 2 dx, and ordinary triple convolution bounded by a fixed constant times dx. The factor in the ordinary bound can also be made at most 2. All the uniform limiting weighted pair bounds deduced from the signed cap therefore hold.
4. The domination can also be achieved simultaneously for arbitrary moving compact abelian phase tags, with dx replaced by the corresponding Haar lift of dx; see the companion [phase theorem](MovingPhaseIntegerModel.md).

This constructs an integer model for a finite part of the exact B₃ restrictions together with the stated continuum restrictions. The construction imposes no prohibition on proper six-site equalities or on five-site equalities such as 2a+b=c+d+e. Thus it is not an integer B₃ counterexample.

## Salem shell model and a discrete random candidate

Use [the critical signed-convolution model](https://github.com/tharunekam/math-work/blob/c833a1c71d40e8310651065b9fc64ce4f0bcf118/research/lefttosolve/Erdos41.erdos_41/CriticalSignedConvolutionModel.md). Fix r=4096 and its compact probability ν⊂[2,3], with |ν̂(t)|≤C(1+|t|)^(−γ) for a fixed γ strictly between 1/3 and 1/2. The geometric measure

    μ = Σ_(k∈ℤ) r^(k/3) (x↦rᵏx)_# ν

is locally finite on [0,∞) and both μ*μ*μ̃ and μ*μ*μ have bounded densities on the full real line. Only these properties and the Fourier decay are used here.

For j≥J₀ large let R_j=rʲ, n_j=R_j^(1/3), and h_j=R_j/(j+1). Generate site weights by taking U_j uniform on [0,h_j], independent of V∼ν, and rounding R_j V+U_j down to an integer. Call its distribution π_j. In the jth shell include each integer t as a candidate independently with probability p_t=c n_j π_j(t), where c>0 is a sufficiently small fixed constant. Shells are disjoint. The uniform jitter gives

    p_t ≤ c(j+1)R_j^(−2/3),       Σ_t p_t = c n_j.

Increasing J₀ makes these legitimate probabilities. The expected rescaled measure of a single shell tends weakly to cν in its own physical coordinates. The normalized fluctuation on every bounded continuous test tends almost surely to zero, first on a countable dense family, by variance ≤O(n_j) before normalization and Σ 1/n_j<∞. In particular the candidate shell counts are (c+o(1))n_j almost surely.

## Bounding expected forbidden configurations

Cancel common summands in any nontrivial equality of triples on at most four sites, or of pairs. On its distinct surviving sites it has the form Σ_i b_i t_i=0 with all coefficients nonzero integers, Σb_i=0, and Σ_(b_i>0)b_i≤3. There are finitely many such coefficient lists. Two distinct sites alone cannot solve a nontrivial translation-invariant equation, so it suffices to exclude configurations on three and four sites. Conversely these exclusions preserve every two- or three-sum equality of the stated type.

For each list with three or four sites having decreasing shell scales R_j≥R_k≥R_l (and ≥R_m in the four-site case), the expected number of ordered realizations on pairwise distinct included sites is at most

    C c³ (R_l²/(R_j R_k))^α                 for three sites,
    C c⁴ n_m (R_l²/(R_j R_k))^α             for four sites,          (1)

where α=γ−1/3>0 and C is independent of the indices and c≤1. Independence on distinct sites lets us multiply their p_t, then drop the distinctness condition when summing these products. The resulting expression is a product of c n_i times a probability for independent rounded variables. An exact integer equality forces the unrounded linear form into an interval of absolute bounded length, since all b_i belong to a fixed finite set.

The law of the unrounded signed linear form has an integrable Fourier transform. Discard the fourth Fourier factor in absolute value, use the large-frequency power bound on each of the two largest factors, and retain both regimes for the third. The integral of the product is at most

    C (R_j R_k)^(−γ) ∫_ℝ |t|^(−2γ)(1+R_l|t|)^(−γ)dt
      = C' (R_j R_k)^(−γ) R_l^(2γ−1).

The integral converges from 2γ<1 and 3γ>1. Nonzero coefficients only affect constants; convolution with each uniform jitter multiplies its Fourier factor by a function of modulus at most one. The bounded interval probability estimate gives (1), including when two scale indices agree.

Fix the largest shell j. For three sites, the ratio in (1) is at most r^(−α(j−l)); summing k,l costs a bounded geometric series with a linear factor. Thus the expected number of three-site conflicts is O(c³), uniformly in j. For four sites, bound the ratio by one and sum n_m with at most O((j−m+1)²) choices of the intermediate scales. This gives at most C₀c⁴ n_j conflicts in expectation. If the smallest index m is below (1−δ)j for fixed δ>0, the same sum is O(c⁴(j+1)³ n_j r^(−δj/3)). All constants include the finitely many site permutations and coefficient lists.

## Almost sure deletion cost at every shell

Count an unordered support satisfying one or more forbidden equations only once. Fix δ=1/28. The three-site configurations and the four-site configurations having a remote index m<(1−δ)j have expected counts whose ratios to n_j are summable in j. Markov's inequality and Borel–Cantelli show that their counts are o(n_j) almost surely. It remains to control the four-site supports near the top scale.

Let X_j count the near four-site supports whose largest index is j. The summands in this random count are indicators of four candidate sites being present. Disjoint supports are independent. Identical supports cost at most E X_j=O(n_j) in the variance. Two distinct supports sharing 1, 2 or 3 vertices use s=7,6 or 5 sites in total. Their two linear equations are linearly independent over the rationals because their supports differ and every coefficient on a support is nonzero. After choosing a pattern, fixing s−2 of the integer sites in [0,4R_j] therefore leaves at most one possible pair of remaining sites: choose the two columns of a nonsingular minor. The total count is O(R_j^(s−2)). Every near site has p_t≤C(j+1)R_j^(−2(1−δ)/3). The joint occurrence probability costs at most its sth power. Thus

    Var X_j ≤ O(n_j) + R_j^(1/3+14δ/3+o(1))
             = O(n_j) + R_j^(1/2+o(1)).

The largest exponent comes from seven sites. The variance divided by n_j² is summable over the geometric scales. Chebyshev and Borel–Cantelli give X_j−E X_j=o(n_j) almost surely, simultaneously for every fixed tolerance by countable intersection.

Delete from the candidate row the largest vertex of every forbidden support on three or four sites, using the original candidate set to define all deletions. The resulting A avoids all such supports. A deleted vertex in shell j was the largest vertex of a conflict whose largest shell is j. Consequently at most C₀c⁴ n_j+o(n_j) vertices are deleted there. Choose c so small that C₀c⁴<c/4. Every sufficiently late shell retains between (c/2)n_j and 2cn_j vertices. The geometric ratio between consecutive shells gives A(X)≍X^(1/3) for every sufficiently large X, including in the gaps between shells.

## All physical tangents

For any sequence R→∞, pass to a subsequence such that R/R_j→β∈[1,r] at the largest j with R_j≤R. The candidate measures then converge on compact physical intervals to cβ^(−1/3)(x↦x/β)_# μ. Indeed each fixed shell offset j+k converges by the shell law already proved; all offsets far below j have total normalized mass at most Cr^(−M/3) for offsets ≤−M, and sufficiently high positive offsets are outside the fixed physical interval. The surviving row is everywhere a submeasure of the candidates, so its every vague tangent is dominated by this same dilate after further subselection. Positive convolutions preserve this domination, including after reflecting a designated factor. Normalized physical dilation preserves constant multiples of dx for triple convolutions because 3·(1/3)=1. Shrink c at the outset until the two resulting caps are at most 2. This completes the physical assertions.

The probability space may be fixed once for the entire argument. The additional almost-sure events needed for the universal phase claim are countable uniform concentration events in the scalar Fourier frequency, as established in the companion note.
