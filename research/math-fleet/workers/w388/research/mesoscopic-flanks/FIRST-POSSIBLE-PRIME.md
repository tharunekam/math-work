# The first fresh prime that can cover both arms of an old gap

Fix C>0. Let x tend to infinity, let 2x≤H≤x² and put V=H/(2x), M=floor V. For D>0, a possible prime label is a prime p∈(x,x+D] for which H<2mp≤H+CD for some positive integer m. Denote their number by K(H,x,D). When H=Y(x), the ordinary upper and lower Jacobsthal bounds in RECIPROCAL-PRIME-BANDS.md place H in this range for all sufficiently large x. The results here concern the locations of the possible new primes. Whether an old pair of survivors actually lies in a shared class depends on the original congruences.

## The exact transition in the real variable

Write Δ for the least D giving at least one possible prime, and define

    d = min(H/(2M)−x, (2x(M+1)−H)/C).

With the prime p replaced by an arbitrary real p, a label exists exactly when D>d. For m≤M the strict lower inequality forces p>H/(2M). For m≥M+1 the strict inequality p>x forces 2mp>2x(M+1). Conversely, if D exceeds the first entry take m=M and p just above H/(2M). If D exceeds the second entry take m=M+1 and p just above x. Small enough positive displacements preserve both upper inequalities. Thus d<Δ. For every fixed 0<ε<1/57 we have the uniform prime estimate

    d < Δ ≤ d + O_(C,ε)(x^(1−ε)).

The implicit constant is independent of H. In particular the exact phase {V} controls the first arithmetic opportunity at its natural x/V scale whenever V=o(x^ε) and the phase stays away from the endpoints. There is a second possibility when V lies very close to the next integer, accounted for by the second term of d. The interval at D=d is empty even when an endpoint matches an integer.

In a maximal covering of [1,H], old left and right survivors have the same parity. Suppose each of two exterior arms has width <x, and the cross-arm survivor distances are in (H,H+CD]. If D≤d, no one prime in (x,x+D] covers two survivors, including survivors on different arms. Assigning one distinct fresh prime to each survivor then proves an exact criterion: a fixed pair of arms can be filled while preserving the original assignments if and only if the number of old survivors is at most π(x+D)−π(x). This also works whenever an explicit prime check gives K=0. The assertion concerns filling the chosen sites. It does not prescribe the survival of new exterior endpoints.

## Prime labels down to polynomially shorter bands

For fixed 0<ε<1/57 and 0<δ₀<min(1,2/C), let δ=D/x satisfy x^(−ε)≤δ≤δ₀. Whenever δV tends to infinity,

    K(H,x,D) ∼ C D log(1+δ)/(2 log x).

The estimates below are uniform, with the real-length endpoint relative error in the moderate V case bounded by O(1/(δV)). In the large V case the prime distribution bound alone suffices, even without referring to individual reciprocal intervals.

For V≤x^(3/10), the possible p form disjoint intervals

    (H/(2m),(H+CD)/(2m)] ∩ (x,x+D].

At most two end intervals on each side are partial, and each full interval has length comparable to D/V for V≥2. Their total measure is (CD/2)log(1+δ)+O_C(D/V), by summing 1/m as in the preceding note. Every uncut interval has length ≥c_C x^(7/10−ε). This is larger than x^(2/3) by a fixed power. The prime number theorem in intervals of length at least x^(2/3), a weaker range than the classical Ingham–Huxley theorem, gives the asymptotic with a uniform relative error for all full intervals. Each clipped interval has at most O_C(D/(V log x)) primes by enclosing it in an interval comparable to a full one and using the same bound. These boundary errors are negligible when δV→∞.

For V≥x^(3/10), put L=log x. We spell out the power margins in the Vaughan and van der Corput argument of RECIPROCAL-PRIME-BANDS.md. Choose κ just above ε, then choose γ and ν so that

    κ+8ε < γ < 3/10−8ε,
    γ+4ε < ν < 1/4−κ/4−ε.

They exist since 17ε<3/10 and 57ε<1. For example at ε=1/60 one may use κ=1/55, γ=31/200, ν=9/40. Take both Vaughan cutoffs x^ν, frequencies 1≤h≤x^κ and the Type II differencing parameter floor(N x^(−γ)). Write A=2hV. Type I costs at most a fixed power of L times x^(2ν)√A+x/√A. After normalization by x these terms are smaller than x^(−2ε) by a fixed power, since A lies between x^(3/10) and x^(1+κ).

For Type II take M'≥N, M'N comparable to x, and both ≥c x^ν. The squared normalized sum costs at most a fixed power of L times

    x^(−ν+γ) + x^((κ−γ)/2) + x^((γ−3/10)/2).

Each term saves more than 4ε in the exponent. To see the bounds before inserting parameters, apply Cauchy in the longer variable, then difference the shorter variable over shifts v<H₀. The m-variable exponential sum for each n,n+v is over a single interval and its second derivative has size comparable to Av/(N M'²). The ordinary second-derivative estimate is O(√(Av/N)+M'√(N/(Av))). The two shifted n-coefficients are retained until their dyadic second-moment estimate. Averaging v and including the diagonal gives H₀⁻¹+√(AH₀/N)/M'+√(N/(AH₀)). All dyadic and divisor factors are logarithmic. Thus on every subinterval J of [x,2x] all these oscillatory von Mangoldt sums are O(x^(1−2ε−c)) for some fixed c>0. The same bound, after harmless log powers, holds for unweighted primes by partial summation and the O(√x log² x) prime-power cost.

Divide (x,x+D] into ceiling(log x) equal pieces. Erdős–Turán for an arc on each piece has two errors. Summed over pieces the cutoff error is O(π(x,x+D]/x^κ), and the exponential-sum error is O(x^(1−2ε−c/2)). Both are o(xδ²/log x), even at the smallest δ. Sandwich the varying arc [1−CD/(2p),1) by its endpoint widths. The accumulated width approximation is O_C(δ²/log x) times the total prime count and therefore o(xδ²/log x). A uniform short-interval prime number theorem counts each piece, since D/log x≫x^(2/3). The weighted main term is

    ∫_x^(x+D) CD/(2t log t) dt ∼ CD log(1+δ)/(2 log x).

The exclusion of fractional part zero records the strict left endpoint H<2mp.

To deduce the bound for Δ, first take V≤x^(3/10). The next prime after either H/(2M) or x is displaced from the chosen point by O(x^(2/3)), uniformly, from the same standard short-interval theorem. For the corresponding m=M or M+1, the minimal D required by this prime is max(p−x,(2mp−H)/C). It exceeds the appropriate geometric entry by at most O_C((V+1)x^(2/3))=O_C(x^(29/30)). Choose whichever entry realizes d. For V≥x^(3/10), the label asymptotic at D=x^(1−ε) gives K>0, and d≥0 suffices. This proves the stated result including phases extremely close to an integer.

## The transition profile and its boundary values

There is also an explicit phase effect at δV→τ with 0<τ<∞. Assume V→∞ and V≤x^(1/6−η₀) for a fixed η₀>0. Define

    w_m = length((m,m(1+δ)] ∩ (V,V+Cδ/2])/(Cδ/2).

Then

    2V log(x) K(H,x,D)/(CD) = Σ_m (V/m)w_m + o(1).

Under p→mp/x the summand is the normalized real measure of exactly one component of the permitted p interval. There are O_(C,τ)(1) components. A full component has length comparable to D/V, which is ≫x^(2/3+2η₀) here. For any clipped piece of length ≥x^(2/3), the short-interval PNT gives an additive error o(D/(V log x)). For a shorter piece, enclosure in one interval of length comparable to x^(2/3) gives the same error. This establishes the formula even for components that become arbitrarily small.

If {V}→η with 0<η<1 and τ−η is not an integer, the sum tends to max(0,1+floor(τ−η)). Indeed the contributing m are floor V−j for j≥0 and η+j<τ, and every such component is eventually full. If η>τ there are exactly zero possible labels for large x, even for real p and regardless of the bound on V. The clipped expression also covers the boundary cases η=0 or 1 and τ−η an integer. Those cases can depend on the finer-scale approach to the boundary.

The finite source `ReciprocalLabels.lean` expresses the possible label count by its exact sum of floor increments and applies that sum to the two-arm inequality. The pinned verification of this new source is tracked separately. The prime-distribution results here use analytic theorems in addition to that finite arithmetic.

## References

* R. C. Vaughan's identity and the van der Corput estimates have exact references and the underlying weighted sums in [the preceding proof](RECIPROCAL-PRIME-BANDS.md).
* H. Iwaniec and M. Jutila, [Primes in short intervals](https://doi.org/10.1007/BF02385465), §1, gives the ordinary prime-number asymptotic and the classical Ingham and Huxley exponent ranges. Only intervals of length at least x^(2/3) are used here. Intervals of a larger variable length may also be covered by consecutive fixed-power intervals plus a shorter end interval.
* K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, [Long gaps between primes](https://doi.org/10.1090/jams/876), supplies the long-gap lower estimate relevant to V→∞ for the actual Y. The earlier note links the recent quadratic upper bound and its normalizations.

No priority claim is made for exponential sums over reciprocals, short-interval prime estimates, or this application.
