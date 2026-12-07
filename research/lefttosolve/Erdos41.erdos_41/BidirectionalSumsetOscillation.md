# Two-sided oscillation and simultaneous one-sided growth of genuine tuple sumsets

Let A be an ordinary B₃ set of positive integers, finite or infinite, and V_h(x) its ordered h-tuple count through x, repeats allowed. For h≤3 one may also use the distinct sumset count S_h(x)=|(hA)∩[1,x]|. Write H_h(x)=x^(−h/3)V_h(x), or H_h(x)=x^(−h/3)S_h(x) in this second case.

For each c>0 and h≥1 there are L>1, κ>0 and X₀, independent of A, such that every X≥X₀ with A(X)≥cX^(1/3) has the following features in [X/L,LX].

* At least κX^(min(h/3,1)) distinct starting integers n satisfy H_h(n+r)−H_h(n)≥κr/X for **every** integer 1≤r≤κX.
* At least κX distinct starting integers satisfy H_h(n+r)−H_h(n)≤−κr/X for **every** such r.

In particular for S=3A, with S(x) its counting function, at least κX starts satisfy

    [S(n+r)−S(n)]/r ≥ S(n)/n + κ  for all 1≤r≤κX,

and another set of at least κX starts satisfies the corresponding bound ≤ S(n)/n−κ. The constants can be reduced to be common in these assertions. For h=1 the upward starts lie immediately before sites of A, giving a positive fraction of the sites in this macroscopic window (whose total count is O_L(X^(1/3))). The upward starts and their full future intervals can be chosen at or before hX, and the downward starts and their full future intervals at or after hX, with the endpoint rounded outwards by one integer if necessary. The same start works at all indicated widths.

There is also a single pooled dilation test. Let a_1,...,a_m>1, with at least two logarithms having irrational ratio, let q_i>0, and choose any positive tuple orders h_i. Put H=max h_i, γ_i=(H−h_i)/3 and

    R_i(x)=Σ_(ordered h_i-tuples with sum s≤x) (x−s)^(γ_i)/Γ(1+γ_i).

Use weight one when γ_i=0, including s=x. For every c>0 there are L>1, δ>0 and X₀ such that at every dense cutoff as above the single quantity

    x^(−H/3) Σ_i q_i [a_i^(−H/3) R_i(a_i x) − R_i(x)]                    (1)

is at least δ at some x∈[X/L,2HX] and at most −δ at another x∈[2HX,LX]. The weights permit cancellation between the individual scale errors. At equal orders this uses the ordinary unsmoothed tuple counts. To use distinct sumsets when h_i≤3, sum the same weight over distinct sum values instead and multiply by h_i! (or absorb that number in q_i). In particular one can pool a pair-sum statistic with weight (x−s)^(1/3)/Γ(4/3) and an unsmoothed triple-sum statistic. No assertion here requires the original A to have a regularly varying counting function.

## Tangent facts and the exclusion of monotone profiles

Let µ_X=X^(−1/3)Σ_(a∈A)δ_(a/X). The uniform interval three-sum bound gives relative compactness along arbitrary X→∞ and moving parents. Each limiting µ is atomless, satisfies µ(I)≤C|I|^(1/3), and has µ([0,1])≥c at the tested cutoffs. The full signed convolution satisfies µ*µ*µ̃≤2 dx: on compact input sets the discrete cancelling diagonals have total normalized mass O(X^(−1/3)), and each proper integer output has at most two ordered representations. Continuous compact input cutoffs followed by monotone convergence handle all input sites. These properties except the specific lower bound are preserved under every positive rescaling r^(−1/3)µ(r·) and subsequent vague limits.

The normalized V_h(xX)/X^(h/3) converge to U_h(x)=µ^{*h}([0,x]) uniformly on compact positive x-ranges. Pointwise convergence follows from atomless positive convolution, bounded inputs and convergence of product measures. Monotonicity and continuity upgrade this to compact uniform convergence. For h≤3, S_h has the same limiting function divided by h!, since repeated-input contributions have lower order uniformly. The density H_h at u=hX is bounded below at the original cutoffs, since V_h(hX)≥A(X)^h. Hence the normalized profiles are nonzero.

No admissible nonzero µ can have U_h(x)=C_h x^(h/3) on (0,∞). Its Laplace transform then makes that of µ proportional to s^(−1/3) by taking the positive hth root. Uniqueness gives µ=K x^(−2/3)dx for K>0. For disjoint R=4^j→∞, restrict x∈(R,1.1R), y∈(1.2R,1.3R) and 0<x+y−z<1. Each region contributes a fixed positive amount to µ³, exceeding the common signed-output capacity after sufficiently many scales. Full details of the Laplace uniqueness and the disjoint boxes are in TwoScaleOscillationOfTrueSumsets.md.

In fact the bounded continuous function t↦e^(−ht/3)U_h(e^t) cannot be monotone on ℝ for a nonzero admissible µ. A bounded positive nondecreasing function has a positive limiting value at +∞; a nonincreasing one does at −∞. Rezoom µ toward that end. The normalized tuple profiles then converge everywhere to a constant, so relative compactness gives a nonzero admissible limit with homogeneous U_h, just excluded. This applies also when the positive profile vanishes on part of the line.

The same rezoom applies if the profile is nonincreasing on the past half-line ending at log h and positive there, or nondecreasing on the future half-line beginning there. Consequently for some fixed L and α>0 each dense cutoff has a rise of H_h by at least α between ordered positions in [X/L,hX] and has a fall of at least α between ordered positions in [hX,LX]. Otherwise increasingly wide windows and vanishing tolerances on the specified side would give exactly the corresponding one-sided monotone positive limiting profile. The arguments apply separately to distinct sumsets through h=3. Integer endpoints may be used after an inessential widening of the window and reduction of α by the continuity estimate below.

## Counting many starting positions simultaneously at every short width

For n,m∈[X/L,2LX] one has the common modulus

    |H_h(n)−H_h(m)| ≤ C_(L,h) [((|n−m|+1)/X)^(1/3) + |n−m|/X].

Indeed fix the first h−1 input sites and count possibilities for the last site in an interval of length |n−m|. The B₃ interval bound and the analogous compact upper count give the estimate for changing the argument, and the normalizing factor has bounded rescaled derivative. A distinct-sum count has no greater numerator increment than V_h.

On the same window, the positive one-step jump of H_h is O_(L,h)(X^(−min(h/3,1))). For h≤3, at most h! ordered representations use a given integer total. For h>3, choose h−3 inputs first and use the order-three bound, for O_h,L(X^((h−3)/3)) tuples at an integer. For all h the negative one-step jump is O_(L,h)(1/X), since the unnormalized counting function is nondecreasing.

Take a rising segment n₁<n₂ with H_h(n₂)−H_h(n₁)≥α. Subtract the linear function θn/X, choosing θ>0 small enough that the new profile P still rises by at least 3α/4 over this segment. Put m(n)=min_(n≤k≤n₂)P(k). The nondecreasing sequence m(n) rises by at least 3α/4. Whenever m(n+1)>m(n), one has m(n)=P(n), the rise is at most the positive one-step jump of P, and P(n+r)≥P(n) for every n+r≤n₂. The modulus just proved shows that the total rise of m during its final floor(εX)+1 positions is at most α/4, for sufficiently small fixed ε and large X: it is bounded by the oscillation of P on that terminal segment. Thus increments totaling at least α/2 occur where at least εX further positions remain. The one-step upper bound furnishes ≳X^(min(h/3,1)) distinct such starts, each with H_h(n+r)−H_h(n)≥θr/X on the common range.

Apply the same argument to −H_h on a falling segment. Now its positive jump is always O(1/X), giving ≳X full-range starts. For distinct triples use the exact identity

    S(n+r)/(n+r) − S(n)/n = [r/(n+r)] ( [S(n+r)−S(n)]/r − S(n)/n ).

As n≥X/L this gives the announced high and low bounds for the actual indicator of 3A. The construction is discrete, including r=1. At an upward h=1 start the counting function must jump at n+1.

## Prescribed geometric sampling phase

One can choose the sampling phase before seeing the row. There are constants L,κ,s₀,X₀ depending on c,h such that for every dense cutoff X≥X₀, every real t₀, and every 0<s≤s₀, use the grid x_j=X exp(t₀+js), j∈ℤ. Within the same multiplicative window there are at least κ/s starts j satisfying

    H_h(x_(j+r))−H_h(x_j) ≤ −κrs   for every integer 1≤r≤κ/s.

There are at least κ/W starting indices with the corresponding positive inequality, where e=min(h/3,1) and

    W=min{(s+1/X)^(1/3), (s+1/X) X^(1−e)}.

In particular for the actual 3A density both signs occur at simultaneous-grid-width starts numbering at least κ min{X,1/s}, and the downward sign has at least κ/s starts. The cap by X on the upward count matters when s≪1/X: one grid increment must then cross an integer carrying a sum.

To see this, view the rising and falling segments in the logarithmic scale variable t=log(x/X); extend their endpoints to the nearest grid sites. The common rescaled modulus gives rise and fall at least α/2, uniformly over the phase, for small fixed s₀ and large X. Subtract θt on a rising segment as before. The final ε/s grid increments account for at most α/8 of the rise of its suffix minima by the modulus, after reducing ε. Positive jumps over a grid increment are O(W): use either the modulus, or sum the integer atom bound through O_L(sX+1) integers, observing that the normalizer decreases. For the negated profile the jump is O(s) since the unnormalized function is nondecreasing and the change of normalizer across one log step is O(s). Counting strict suffix records proves the assertions. Constants can be chosen so s₀<κ/2 for the lower bound on the common width, by first fixing the positive constants and then shrinking the allowed s₀. For h=3 the sign and magnitude of the average raw 3A indicator on each sampled interval also follow by the same density identity, with its real endpoints.

Under the stronger hypothesis A(w)≥c' w^(1/3) for every sufficiently large w, the upward-start bound improves to ≳_(c,c',h) (s+1/X)^(−h/3) for h=1,2 on sufficiently coarse intervals sX. Indeed, extend every ordered h-tuple of sum in an interval of length w by any 3−h ordered sites from A∩[1,w]. The resulting triples land in an interval of length at most (4−h)w and each integer has at most six ordered triples. Hence the number of the original tuples is at most C(w+1)/A(w)^(3−h)≲_(c') w^(h/3). Use this sharper increment estimate on intervals sX above the fixed lower-bound threshold, and the one-integer atom estimate for the remaining fine grids (with a constant then depending also on the threshold). This conditional observation accounts for local pair-sum sparsity on every interval seen by a proposed counterexample.

## Explicit directional excursions for the original counting function

For h=1 write H(t)=A(t)t^(−1/3). Take 0<c≤3 and put

    J=1+ceil(2¹⁷/c³),  D=16·4^J,  η=c/(100D),
    N=1+ceil(3/η),      L=D^N.

For every real X≥L with H(X)≥c there exist X/L≤u<v≤X with H(v)−H(u)≥η, and there exist X≤w<z≤LX with H(w)−H(z)≥η. All parameters are explicit, and the argument works directly for finite rows. If c>3 the hypothesis is impossible. The first side can contain the first dense block of a finite row, while the second side includes its subsequent decay.

Indeed 0≤H(t)≤3 for t≥1, by counting unordered triple sums through 3t. If the future fall fails, H(t)≥H(X)−η throughout the future window, and consecutive values at X,D X,...,D^N X have some increment at most 3/N<η by telescoping. Any intermediate value in this block of ratio D lies between the initial value minus η and the final value plus η, because no fall reaches η. If the past rise fails, apply the same argument along X,X/D,...,X/D^N in reverse order. In either case this finds a block [b,Db], b≥1, and k≥c−η such that |H(t)−k|≤2η throughout it.

For R=16·4^j, 0≤j<J, and any unit grid cell (lb,(l+1)b] contained in [Rb,3Rb], the number of sites satisfies

    A((l+1)b)−A(lb)
       ≥ b^(1/3)[k(3R)^(−2/3)/3 − 4η(3R)^(1/3)]
       ≥ (c/12) b^(1/3) R^(−2/3).

For the last inequality use R≤D/4, η=c/(100D), and k≥c−η. Choose an x cell of index i∈[R,5R/4), a y cell indexed by k'∈[3R/2,7R/4), and a z cell of index i+k'−1. Every selected tuple has x<y<z and 0<x+y−z<3b. Distinct tuples never have the same signed output: the B₃ identity between two such tuples forces the two negative sites to be equal since neither equals a positive site from its own tuple, and then identifies the ordered positive sites. The boxes for all pairs and stages are disjoint. Each stage therefore supplies at least c³ b/(16·12³) signed outputs in the same interval, which contains at most 3b integers. Our J exceeds 3·16·12³/c³. This is a contradiction.

Even the single-step grid test is completely effective for h=1. With η,L as above take τ=(η/100)³, X≥2L/τ, and any prescribed grid X exp(t₀+js) of log spacing 0<s≤τ. In the past half-window there are consecutive grid sites x,exp(s)x with

    H(exp(s)x)−H(x) ≥ ηs/(2 log L),

and in the future half-window another adjacent pair with the reverse inequality ≤−ηs/(2 log L). Both endpoints can be taken inside the relevant half-window. Indeed for y≥X/L and 0≤u≤s one has

    |H(exp(u)y)−H(y)| ≤ 3(exp(u)−1+1/y)^(1/3) + 3(exp(u)−1).

This follows from the interval triple-sum bound A(I)≤3(|I|+1)^(1/3) and the change of the normalizer. The right side is less than η/8 in the stated range. Move both endpoints of each explicit excursion to grid sites in its half-window within log distance s. The resulting rise or fall exceeds η/2, so summing the single-step differences over at most (log L)/s intervening grid intervals yields the claim. This covers spacings even below the integer mesh.

## One explicit interval of permissible single-factor tests

Put J=1+ceil(2¹⁸·2h/c³) and ε₀=1/(1152·4^J). The following conclusion needs only one factor and the permissible interval is explicit. There are common L,δ,X₀ depending on c,h such that for every dense X≥X₀ and every 1<a≤1+ε₀ the difference quotient

    [H_h(au)−H_h(u)]/log a

takes a value ≥δ at real u∈[X/L,hX] and another ≤−δ at u∈[hX,LX]. This includes arbitrary a tending to one with the particular horizon. The other constants here have not been optimized or explicitly bounded.

To verify the interval, first suppose at a fixed a∈(1,1+ε₀] a nonzero limit with µ([0,1])≥c has no positive difference for H_h on the past u≤h, or has no negative difference on the future u≥h. Along powers of a its normalized h-sum counts are eventually monotone and bounded toward the corresponding end. Follow them toward the increasing-value end, forward or backward as appropriate. After extraction a rezoom limit has an exactly a-periodic normalized h-sum profile, preserving at x=h at least the value of the original profile there. The periodic identity follows since each monotone orbit has the same limit when its integer index is increased by one. Equivalently its U_h(h)≥c^h, and the same follows after cancelling the fixed h! for a distinct sumset. Thus µ_*([0,h])≥c. Positive Laplace roots transfer the exact period to µ_* itself: µ_*([0,at])=a^(1/3)µ_*([0,t]). Write K=µ_*([0,1]); comparison at consecutive powers of a gives K≥c/(2h)^(1/3) and

    |µ_*([0,t])−K t^(1/3)| ≤ K(a−1)t^(1/3)  for all t>0.

For j=0,...,J−1 use R=16·4^j. Every unit cell (l,l+1) contained in [R,3R] has mass at least K R^(−2/3)/12. Indeed the difference of the power function at its endpoints is ≥(3R)^(−2/3)/3, and the error at the two endpoints is at most 2(a−1)(3R)^(1/3). We have (a−1)R≤1/72 and the measure is atomless. Choose x-cell index i∈[R,5R/4), y-cell index k∈[3R/2,7R/4), and z-cell index i+k−1. These R²/16 disjoint products each belong to the signed output slab 0<x+y−z<3, and the x ranges at different stages are disjoint. Their mass per stage is at least K³/(16·12³). The total for the chosen J exceeds 6, while signed convolution domination gives at most 6. This excludes the single fixed factor despite the lack of an independent second one.

Finally, if the stated uniform difference-quotient theorem fails, take expanding windows and slopes a_n in the compact closed factor range; pass to a limit. When a_n→a>1 the previous argument applies by compact uniform convergence. When a_n→1 and the failed upper sign, for example, gives H_n(t+s_n)−H_n(t)≤o(s_n) in logarithmic coordinates with s_n=log a_n, telescope floor(v/s_n) times for each fixed v>0. The residual interval of length at most s_n contributes o(1) by compact uniform convergence to a continuous function. On the prescribed past half-line the limit is nonincreasing and positive at its right endpoint, already excluded. The opposite sign is identical after negation. This proves the uniform statement. It gives a separate explicit permissible factor interval alongside the stronger simultaneous integer-width conclusions at their own nonexplicit common scale.

## Why one positively weighted mixture must oscillate in both directions

Assume that one indicated sign in (1) fails uniformly. Take increasingly long windows on its prescribed side and vanishing error tolerances. Write u_i=log a_i, t₀=log(2H), and Z_i(t)=exp(−Ht/3) R_i^µ(exp(t)). In a tangent the physical-scale defect D_x(t)=Σ_i q_i[Z_i(t+u_i)−Z_i(t)] is nonnegative on [t₀,∞) in the missing-future-fall case, or nonpositive on (−∞,t₀] in the missing-past-rise case. For γ>0 the normalized Riesz means converge by compact-product integration of the continuous kernel, or by integrating the ordinary cumulative counts. For γ=0 use the compact convergence above. Repetitions in distinct sumsets of order ≤3 contribute a locally uniform lower-order error even after the additional weight.

The bounded function J(t)=Σ_i q_i∫_0^(u_i)Z_i(t+s)ds is positive at t₀, since all tuples drawn from [0,1] have sum at most H. It satisfies J'=D_x. Thus J remains at least J(t₀)>0 toward the relevant end of the line, and D_x is integrable on that half-line. Translate to that end and extract a vague limit of the rescaled measures. Their Riesz profiles converge uniformly on compacts as above. Every translate of the integrable half-line defect tends to zero in local L¹, while the J lower bound persists. This supplies a nonzero limit with D_x identically zero on the entire line. In what follows µ denotes this limit.

Write F(s)=∫e^(−sx)dµ(x) and G(t)=e^(−t/3)F(e^(−t)). For s>0 direct nonnegative integration gives

    ∫_0^∞ e^(−sx) R_i^µ(x) dx = s^(−1−γ_i) F(s)^(h_i).

Here R_i^µ is the limiting Riesz integral. Multiply the Laplace transform of the zero physical defect by s^(1+H/3). Because γ_i+h_i/3=H/3, one obtains the following identity at t=−log s:

    D(t)=Σ_i q_i [G(t+log a_i)^(h_i)−G(t)^(h_i)] = 0.

The bounded continuous nonnegative G is nonzero. Under subsequent critical dilations, these log-Laplace profiles converge locally uniformly whenever the measures converge vaguely: the interval bound controls the exponential tail uniformly, and similarly bounds the derivatives on compact positive frequency intervals.

For equal orders and just two steps there is a direct harmonic proof. If Z=G^h satisfies Z(t)=q Z(t+u)+(1−q)Z(t+v), iteration expresses Z as a binomial average of translates based at t+nu and spaced by v−u. The total variation distance between a binomial law and its unit translate is its largest point probability, by unimodality. This tends to zero at rate O_q(n^(−1/2)), so bounded Z is invariant under v−u. Substitution gives invariance under u and v; incommensurability and continuity make it constant.

For arbitrary positive powers and finitely many steps, take another translate-limit of the zero-D profile at positions approaching the global supremum of G. This produces an admissible nonzero profile G_* with the same identity that attains its supremum K>0 at zero. Every term in D(0) is then nonpositive; positive coefficients and strictly increasing powers force all G_*(log a_i)=K. Repeating gives K on the nonnegative additive semigroup of these logarithms. Two incommensurate positive steps u,v give an asymptotically dense semigroup: for any ε>0 a finite list of nonnegative multiples of v gives an ε-net modulo u by irrational rotation, and sufficiently large real t may then be approximated within ε by nu+mv with n,m≥0. The log-Laplace profiles have a globally bounded first derivative by the uniform interval bound after scaling to frequency one. Therefore G_*(t)→K as t→+∞. A final rezoom gives G identically K and the forbidden homogeneous measure. This proves both signs of the pooled test, including the possible cancellations between different orders.

The companion checks/verify_bidirectional_sumset_oscillation.js exhausts the 1,098 ordinary B₃ subsets of [1,18] with at least three elements. It verifies 339,991 integer width inequalities and raw-density identities at 46,756 suffix records across both signs, checks the shifted-binomial identity on 45 exact rows, checks 2,430 strictly ordered signed outputs and seven calibrations of the quiet-block constants, and checks six fractional Laplace ratios numerically. The compactness and convolution arguments are analytic.

All conclusions describe forced distributional oscillations. They coexist logically with a positive lower cubic counting bound, so they leave unrestricted Erdős #41 open.
