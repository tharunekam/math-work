# Arbitrarily short exact dilation periods under the full signed tangent bound

For every real dilation factor a>1 there is a nonzero locally finite positive measure µ on (0,∞), and a constant c_a>0, with all of the following properties:

    µ(aE)=a^(1/3) µ(E) for every Borel set E,
    µ([0,x]) ≥ c_a x^(1/3) for every x>0,
    µ*µ*µ̃ ≤ 2 dx on the whole real line.

Consequently every normalized h-fold cumulative convolution x^(−h/3)µ^{*h}([0,x]) is exactly invariant under the single dilation a. All its normalized Laplace transforms have the same period. Its support can have Hausdorff dimension exactly 2/3. Its critical dilation periods are exactly a^ℤ; in particular a is the fundamental factor. Taking a critical dilation of µ through a log-uniform phase in [0,log a) supplies a stationary law on such measures. The measures have a uniform interval bound µ(I)≤(6|I|)^(1/3), since three sites of I land in an interval of length 3|I| under the signed map. These models do not arise here from integer rows.

The single-factor result of BidirectionalSumsetOscillation.md excludes a whole explicit neighborhood of 1 at each fixed positive density c. The family below shows that a uniform neighborhood valid for every c cannot follow from the continuum signed bound, even for exactly periodic tangents with a lower bound at every scale.

## A shell which avoids every phase of the geometric sequence

First take a=3^(1/m) for an integer m≥1. This fixed-radix case supplies examples arbitrarily close to one and records the argument with explicit digit intervals. Let ℓ=log a. Choose an integer k so large that for B=3^k and Q=B^4,

    4(1+log(Q/B))/B < ℓ/2.

In base Q independently at every surviving parent choose one residue class uniformly modulo B and retain all Q/B children in that class. The resulting random Cantor set K⊂[0,1] supports a probability with integer Fourier decay O((1+|n|)^(−p)) for any fixed 1/3<p<3/8, almost surely. Indeed the branching number is Q^(3/4), each child has inclusion probability 1/B, and choices at distinct parents are independent. The fixed radix and branching hypotheses are exactly those of P. Shmerkin, *Salem sets with no arithmetic progressions*, theorem 2.1, IMRN 2017, 1929–1941 (arXiv:1510.07596). To obtain all real frequencies choose a nonnegative smooth cutoff supported inside (0,1) with positive integral against this atomless measure and normalize the weighted measure ν. For real ξ write ξ=n+t with integer n, |t|≤1. The periodic smooth function made from the cutoff times exp(−2πitx) has Fourier coefficients decreasing faster than every fixed power, uniformly in t. Their convolution with the integer Fourier coefficients gives the real-frequency bound. The support remains in K.

If x,y∈K and x>y, use the first digit at which their addresses differ. At this common parent the digits differ by jB with 1≤j≤Q/B−1, while the remaining tails are at distance ≤1. Thus

    x−y ∈ Q^(−n) [d−1,d+1],   d∈{B,2B,...,Q−B},   n≥1.

Endpoint address ambiguities cause no problem: choose surviving addresses, whose first unequal digits differ by at least B>2. Because Q is a power of a, all positive logarithmic differences modulo ℓ lie in the union T of the images of [log(d−1),log(d+1)] on the circle of circumference ℓ. The total length is at most

    Σ_(j≤Q/B−1) 4/(jB) ≤ 4(1+log(Q/B))/B < ℓ/2.

This is a finite closed union. Select θ with positive circular distance ρ from −T, then take ε=exp(θ)a^(−N)>0 for an arbitrarily large positive integer N. All nonzero positive differences ε(x−y) have logarithm at least ρ away from ℓℤ. Impose log(1+ε)<ρ/2, and write F=1+εK. Uniformly for x,y,z∈F, any integer j and for either sign of the ordered difference, we obtain

    |x−y−a^j z| ≥ η a^j,     η=min(1,1−exp(−ρ/2))>0.                 (1)

For x≤y the estimate is immediate; for x>y divide the difference by a^j z and use the logarithmic separation. Additional reductions of ε by integral powers of a preserve θ,ρ and the conclusion.

## Separation when the two largest shells are unequal

The powers of a admit no equality a^i+a^j=a^k, even for arbitrary integer exponents. Divide by the smaller summand to write 1+a^u=a^v with integers 0≤u<v. The minimal polynomial of a is X^m−3 by Eisenstein at 3. On writing every exponent modulo m, the basis 1,a,...,a^(m−1) forces all three residues to be zero. The only remaining possibility would be 1+3^s=3^t for integers 0≤s<t, impossible modulo 3 if s>0, and impossible since 2 is not a power of 3 if s=0. This also covers m=1.

For integers 1≤i≤j, the points (a^(−i),a^(−j)) have compact closure after adjoining (a^(−i),0) and (0,0). On this compact set every one of |1±u±v| has a strictly positive minimum, by the preceding independence and u≤a^(−1)<1. Let d₀ be the common minimum and reduce ε to be smaller than min(d₀/6,1/4). If R>b≥s are powers of a, and x,y,z∈F, every signed combination of Rx,by,sz has magnitude at least d₀R/2 by comparison with the centers. For R=b with the largest two terms of the same sign the magnitude is at least (1−ε)R. For R=b with the largest terms of opposite sign apply (1) to s/R. Thus for all R≥b≥s, every sign choice has

    k₀s ≤ |±Rx ± by ± sz| ≤ 4R                                         (2)

with k₀>0 depending on a and the shell. Equality of all three scales is allowed.

## Summing the signed densities over all shells

Transport ν to F and call the resulting probability σ. Its real Fourier transform still decays to order p with a constant depending on ε. Set

    µ₀=Σ_(R∈a^ℤ) R^(1/3) (x↦Rx)_# σ.

This is locally finite and obeys exact critical dilation covariance. All shells with R≤x/(1+ε) belong to [0,x], so summing their geometric masses gives µ₀([0,x])≳_(a,ε) x^(1/3) for every x.

For an ordered triple of shells of sizes R≥b≥s the product of the three shell masses times the Fourier integral is at most

    C (Rbs)^(1/3) R^(−p)b^(−p)
                      ∫_ℝ |ξ|^(−2p)(1+s|ξ|)^(−p) dξ
      ≤ C' (s/R)^(p−1/3)(s/b)^(p−1/3).

The integral at zero converges since 2p<1, and that at infinity since 3p>1. The signed convolution of the three shell measures therefore has a continuous density with this supremum bound, independent of the placement or signs of its three shells. By (2) its support lies at k₀s≤|t|≤4R. Write R/s=a^d and b/s=a^e, where 0≤e≤d. At each fixed nonzero t and given d,e only d+O_(a,k₀)(1) choices of s can contribute. Summation of

    Σ_(d≥0) Σ_(0≤e≤d) (d+C) a^(−(d+e)(p−1/3))

converges. The six possible shell orderings alter the bound by at most a factor of six. Countable summation of the positive measures gives a global bounded density; the point zero carries no mass because every fixed shell convolution is absolutely continuous. Multiplying µ₀ by a sufficiently small positive constant gives the advertised signed cap and preserves a positive c_a. No quantitative lower bound uniform in a is asserted.

For the stationary law take t uniform on [0,ℓ) and use E↦exp(−t/3)µ(exp(t)E). Exact periodicity identifies the endpoints, and every subsequent dilation translates the uniform phase modulo ℓ. This construction complements the earlier large-radix model using phase exclusion modulo an arbitrarily short logarithmic period.


## Variable radices for every nonresonant real factor

Suppose 1+a^u≠a^v for all integers 0≤u<v. The compact center separation applies verbatim, by division by the smaller summand. Put T=a^L for a large positive integer L, and take Q_n from {floor T, ceil T}. If T is an integer, take Q_n=T throughout. Otherwise choose Q_n=ceil T when the cumulative error E_(n−1)=Σ_(j<n)log Q_j−(n−1)log T is nonpositive, and take floor T when this error is positive. Then |E_n|≤2/T for every n, since each step moves toward zero by at most 2/T.

Set B=floor(T^(1/4)) and at each level n choose, independently for each parent, a uniform cyclic translation modulo Q_n of the digit set

    {0,B,2B,..., B floor(Q_n/(2B))}.

The fixed number of children at this level is ≍T^(3/4), each possible child is equally probable, the radices are bounded, and the branching-dimension lower limit approaches 3/4 as L is increased. Fix 1/3<p<3/8 and take L sufficiently large to get dimension greater than 2p. Shmerkin's theorem 2.1 allows this deterministic variation of the radices and branching numbers. Its real-frequency extension above still applies.

At a first unequal digit all possible positive digit differences have the form d=jB or d=Q_n−jB with 1≤j≤Q_n/(2B). The positive real difference belongs to (Q_1⋯Q_n)^(−1)[d−1,d+1]. Its logarithm modulo ℓ belongs to the union, over both possible radices and both sets of differences, of [log(d−1)−2/T,log(d+1)+2/T]. Indeed n log T is a multiple of ℓ and |E_n|≤2/T. The total length is O(log(T)/B): the jB part has harmonic sum O(log(T)/B), the differences Q_n−jB are ≥Q_n/2, and the 4/T enlargement occurs only O(T/B) times. Taking L large makes this total less than ℓ/2. Choosing the complementary phase and the relative shell width ε now establishes (1) exactly as above. All remaining steps, including (2) and the bounded Fourier sum, apply to every nonresonant real a.

The excluded factors at this stage form a countable set of algebraic numbers, being roots of X^v−X^u−1. Among factors a for which a^m is an integer M for some m≥1, only a=2^(1/v) can be resonant. In fact every algebraic conjugate z of a has |z|=a, since z^m=M. If 1+a^u=a^v, equality in |1+z^u|≤1+a^u forces z^u=a^u and then z^v=a^v. Thus a^u and a^v are rational algebraic integers. If u>0 then Bézout gives a^g rational for g=gcd(u,v), and this algebraic integer is an integer ≥2. Since it divides both a^u and a^v, it cannot divide their difference 1. Hence u=0 and a^v=2. In that case the same argument shows this is the only resonance after rescaling by the smallest power.

## Resonant dyadic factors, including exact doubling

Let a=2^(1/m) for m≥1. Now Q=2^(8k) and B=2^k with k a sufficiently large multiple of 16. Write T=Q/B=2^(7k)=P^n with P=2^16 and n=7k/16. A large subset S of [0,T/4) with no nontrivial three-term arithmetic progression can be constructed directly. Use the integers whose n base-P digits all lie in {0,...,2^14−1} and have the same sum of squared digits. For a most frequent squared length the cardinality is at least 2^(14n)/(1+n·2^28). In an equation x+y=2z the digit sums have no carries and the three corresponding vectors have the same norm, forcing x=y=z. The range restriction eliminates wraparound in the congruence modulo T. Consequently B·S modulo Q has no nonconstant modular midpoint triple, including repeated endpoints, and every two of its digits have difference divisible by B. These properties survive each uniform random cyclic translation.

Use those random translated child sets in the earlier fixed-radix construction. The dimension d=log|S|/log Q tends from below to 98/128>2/3. Choose k so d>2/3 and (4/B)(1+log(Q/B))<ℓ/2. We obtain both shell-difference phase exclusion (1) and Fourier decay with p>1/3. For input sites x,y,z of the compact unshifted Cantor set, if the three addresses cease to share a prefix at level n', their digit combination dx+dy−2dz is a nonzero multiple of B: a zero modulo Q would force identical digits at this common parent. The remaining tails have absolute combination at most 2. Thus

    |x+y−2z| ≥ (B−2)Q^(−n').

For small t>0 let n' be the largest integer with t<(B−2)Q^(−n'). All triples with |x+y−2z|≤t must share a prefix of length at least n'. Each of the |S|^(n') cylinders has original probability |S|^(−n'), so their triple probability is at most |S|^(−2n')=O(t^(2d)). The smooth cutoff used for real Fourier decay changes each probability by at most a fixed factor. Translation into F cancels in the midpoint combination and introduces only its fixed dilation ε. Hence the same small-interval estimate applies to the compact signed convolution σ*σ*(x↦−2x)_#σ.

Its Fourier transform is O((1+|ξ|)^(−3p)), giving a continuous density f which is Hölder of each exponent 0<β<3p−1, by Fourier inversion and |exp(iu)−1|≪|u|^β. Its integral on [−t,t] is O(t^(2d))=o(t), so f(0)=0 and |f(y)|≲|y|^β near zero.

Remove the isolated center pair (b/R,s/R)=(1/2,1/2) when obtaining the nonresonant compact separation. At this ratio only the sign choice with the largest term opposite to the two identical smaller terms is resonant. The remaining shell triples still satisfy (2), including those with the two top scales equal. A resonant triple with smaller scale r contributes the density 2^(1/3) f(±t/r): its critical mass scales as r and its spatial stretch also scales as r. For t≠0 such shells have r≳|t| by compact support, and summing over those r gives a convergent tail from the estimate (|t|/r)^β. A bounded geometric number of scales near |t| use the global bound on f. At zero none has an atom. Combining this with the previous nonresonant shell sum yields the advertised global signed density for every dyadic root.

For example, exact doubling makes all the normalized tuple profiles unchanged between x and 2x, under every phase of the stationary law. Realization of these continuum examples by critical integer B₃ rows remains open.

## All remaining algebraic resonances

For a fixed a>1 there are only finitely many identities 1+a^u=a^v with 0≤u<v, because a^u(a−1)≤1. If one occurs then a is algebraic (and an algebraic integer). It is enough to handle finitely many real algebraic weights λ=b/R in (0,1), with R=b+s, where R,b,s run over the powers of a. Each normalized resonant triple has the shape λx+(1−λ)y−z after dividing by its largest scale, permuting fields and possibly reversing all signs. Write Λ for this finite set of weights. The following digit construction works for an arbitrary finite set of real algebraic weights in (0,1).

**Finite alphabet lemma.** For every exponent t<1, and every sufficiently large integer M, there is an integer set E⊂[0,M] of cardinality at least M^t such that for every λ∈Λ and any x,y,z∈E which are not all equal,

    |λx+(1−λ)y−z| ≥ 4.                                                   (3)

Here all sufficiently large size thresholds may depend on Λ and t. A uniform margin matters for surviving digit tails and for changing radices.

To prove this, work in the number field F generated by the finitely many weights, using its given real embedding as the distinguished coordinate. Its integers form a full lattice under all real and complex embeddings, counting one complex coordinate per conjugate pair. The lattice fact also follows by using the order generated by an integral primitive element and the nonsingular Vandermonde matrix of its embeddings, with real and imaginary coordinates for the complex pairs. Let d_F denote the field degree. Fix a covering radius for that lattice. For every sufficiently large D the embedded integers with distinguished coordinate in [0,D] and all other embeddings bounded in absolute value by a fixed C contain at least c₁D distinct elements. For example take target points on the distinguished coordinate axis spaced at more than twice the covering radius, staying that radius away from the two ends; nearby lattice points must be distinct. Denote the resulting finite set by S.

For all λ∈Λ there is a common g>0, independent of D, such that every nonzero combination λx+(1−λ)y−z, and every nonzero difference x−y, for x,y,z∈S has distinguished absolute value at least g. Indeed a fixed positive integer clears the denominators of all coefficients into algebraic integers. At every other embedding all their combinations are bounded by a common constant because S has bounded internal coordinates. The product of all conjugates of a nonzero algebraic integer is a nonzero rational integer, proving this lower bound. Reduce g to be at most 1.

Take an integer base P≥1+4D/g, rounded up to the nearest available integer, and encode vectors (x₀,...,x_(n−1))∈S^n by the real number Σ_j x_j P^j. Restrict to the most frequent value of the algebraic integer Σ_j x_j². There are at most C_F(nD²+1)(n+1)^(d_F−1) possible values, by lattice-point counting in the box with distinguished bound nD² and all other embeddings bounded by n C². For this upper bound, disjoint translates of a fixed small ball around the lattice points fit in the coordinate box enlarged by that radius in each direction. Hence the retained class has at least

    (c₁D)^n / [C_F(nD²+1)(n+1)^(d_F−1)]

vectors. If λX+(1−λ)Y=Z coordinatewise for three retained vectors, strict Euclidean convexity in the distinguished real embedding implies X=Y=Z, since all three have identical squared norm. Otherwise the highest nonzero coordinate of this combination has absolute size at least g. The sum of all lower positional contributions is bounded by D(P^j−1)/(P−1) at highest index j, so the encoded real combination has absolute value at least (g/2)P^j. The same positional argument gives separation between different codes. Multiply the codes by 12/g and round to nearest integers; the convex-combination error from rounding is at most 1, so (3) follows, and codes remain distinct.

The rounded integers range in [0,C₀P^n] for a constant C₀ independent of n. The lower exponential rate in n is log(c₁D), while log P/log D→1 as D→∞. Fix D so large that log(c₁D)/log P>t. For a given large M use the largest n with C₀P^n≤M and absorb the polynomial losses, giving ≥M^t points. In fact the lemma gives ≥M exp(−C_Λ sqrt(log M)) points: take D comparable to exp(sqrt(log M)) and n the largest index with C₀P^n≤M. The constants c₁,g and the ratio P/D are independent of D, and C₀ can be bounded independently of D since the codes are at most (12/g)D P^n/(P−1)+1. The positional rounding loss, the incomplete final positional digit, the factor (c₁D/P)^n, and the squared-norm class count all have logarithmic cost O_Λ(sqrt(log M)). This proves the alphabet lemma.

Return to the tracked radices Q_n∈{floor(a^L),ceil(a^L)} from the preceding construction, with T=a^L large. Put B=floor(T^(1/8)) and select 0<τ<min_(λ∈Λ){λ,1−λ}/10, also τ<1/10. At each parent at level n take a uniform cyclic translation, modulo Q_n, of B times an alphabet given by (3) inside [0,floor(τQ_n/B)]. Choose t<1 with (7/8)t>2/3. As L increases both possible radices have branching number ≥Q_n^d for one fixed d>2/3. The independent translations give the same Fourier decay p>1/3 as before. The positive ordinary digit differences are jB or Q_n−jB, with j≤τQ_n/B, so the previous forbidden-phase length bound O(log(T)/B) and the complementary choice of ε still hold.

Check the weighted digit gap after cyclic wrapping. Each translated digit equals v+h−Q_n e, where v is an original digit in [0,τQ_n], h is the common translation, and e∈{0,1}. If the three wrap indicators are identical, the combination λd_x+(1−λ)d_y−d_z reduces to its original value and has magnitude at least 4B unless all digits coincide. If the indicators are not all equal, |λe_x+(1−λ)e_y−e_z| is at least min(λ,1−λ). The original sum has magnitude at most τQ_n, so after wrapping the weighted difference still has magnitude at least (min(λ,1−λ)−τ)Q_n, which exceeds 4B for large T. This verifies a uniform weighted digit gap for all the chosen weights.

At the first level j with unequal children the remaining normalized tails contribute at most 1 in the weighted combination. Therefore

    |λx+(1−λ)y−z| ≥ (4B−1)/(Q_1⋯Q_j).

If a triple combination is within a small radius r of zero, its three addresses must agree through the largest n with r<(4B−1)/(Q_1⋯Q_n). The total probability is at most the inverse square of the surviving cylinder count, ≤(Q_1⋯Q_n)^(−2d)≪r^(2d); the latter uses the fixed upper radix bound. A bounded smooth cutoff, normalization, and transport into F=1+εK only change constants. For each λ the corresponding three-fold density f_λ is Hölder of an exponent β>0 by Fourier decay (rescaling the frequency by the fixed positive λ and 1−λ is harmless). Since 2d>1 its value at zero vanishes. The finitely many resonant triple families can now each be summed as in the dyadic case, using |f_λ(t/R)|≪(|t|/R)^β for R≫|t|. The nonresonant pairs retain positive compact separation after removing these finitely many isolated centers. This completes the construction for every a>1.

## Endpoint dimension for every prescribed fundamental factor

The measure can in addition have support of Hausdorff dimension exactly 2/3. We give the estimates because the resonant shell summation now needs a logarithmic modulus. Use the corresponding fixed or tracked radices above and any of the eligible digit alphabets of size ≥Q_n^d, d>2/3. Thin them deterministically before random cyclic translation. Write M_n=∏_(j≤n)Q_j and P_n for the product of the thinned branching numbers. The latter can be chosen to satisfy

    P_n ≍ M_n^(2/3) (n+n₀)^17.

For example prescribe child targets Q_n^(2/3)((n+n₀)/(n−1+n₀))^17 with a fixed large n₀. At each stage take the floor or ceiling of this target according as the cumulative logarithmic error in P_(n−1) is positive or nonpositive. Each step moves toward zero by a uniformly bounded amount. With large n₀ and sufficiently large radices every chosen child number fits inside its alphabet, even after rounding. All digit-spacing and weighted-gap proofs survive thinning. Cylinder masses are exactly 1/P_n before the smooth cutoff.

Here is the endpoint Fourier estimate. The level-n measure is uniform on each surviving mesh interval with its cylinder mass. The next increment in its integer Fourier transform at k factors as the common transform of a normalized interval of length 1/M_(n+1) times a discrete Fourier sum on the M_(n+1)-mesh. The latter is a sum of P_n conditionally independent mean-zero parent contributions, each of absolute value at most 2/P_n, and depends only on k modulo M_(n+1). The uniform cyclic translations give the zero conditional means. Hoeffding's inequality on the real and imaginary parts and a union bound on the at most Q_max^(n+1) residues show, almost surely, that all these mesh sums are O(sqrt((n+1)/P_n)) simultaneously at all sufficiently large n. Choose the concentration constant large enough to make the exceptional probabilities summable, then absorb the finitely many other stages. The interval transform is at most min(1,M_(n+1)/|k|) in magnitude. Thus the n-th increment is bounded by

    C M_n^(−1/3)(n+1)^(−8) min(1,M_(n+1)/|k|).

Summing on the two sides of the frequency level M_j≤|k|<M_(j+1) gives O(|k|^(−1/3)(log(2+|k|))^(−8)), since mesh ratios are bounded above and bounded away from one. Smooth interior localization gives the same bound at all real frequencies. The support dimension is at most 2/3 by the P_n cylinder covers. For each d'<2/3 the original cylinder masses satisfy P_n^(−1)≲M_n^(−d'); an interval just longer than a mesh cell meets at most Q_max+2 cells of that mesh. This yields the Frostman bound with exponent d', also after bounded smooth weighting, so the supporting measure has dimension exactly 2/3. Countably many geometric shells preserve this support dimension.

For R≥b≥s set A=R/s, B'=b/s and substitute y=s|ξ| in the triple Fourier integral including the critical masses. Using the endpoint bound, the algebraic factors admit the upper bound y^(−2/3)(1+y)^(−1/3). On y<A^(−1/2) the integral is O(A^(−1/6)). On the complementary range the logarithm from the largest frequency is at least c log(2+A). The remaining factor log(2+y)^(−8) from the smallest frequency makes the integral of y^(−2/3)(1+y)^(−1/3) finite. Each shell triple consequently has density bounded by C(1+log(R/s))^(−8). At fixed nonzero output and fixed gap d=log_a(R/s), nonresonant triples have at most O((1+d)^2) possibilities for the intermediate and smallest scales, so the same global density summation converges.

For each resonant λ the small-ball estimate is O(r^(4/3)) from the thinned cylinder squares. Its fixed-shape density f_λ has transform O((1+|ξ|)^(−1)log(2+|ξ|)^(−24)). Therefore f_λ(0)=0 and

    |f_λ(y)| ≲ (log(2+1/|y|))^(−23)  for 0<|y|≤1.

To verify the modulus, split Fourier inversion for f_λ(y)−f_λ(0) at |ξ|=|y|^(−1/2). The lower part is bounded by O(|y|^(1/2)) times the integral of its transform, and the high-frequency tail by the stated logarithmic term. The resulting resonant sum over R≫|t| converges by a logarithmic-gap series of exponent 23. This gives the full signed bound at endpoint dimension, simultaneously with every previously specified fundamental period. The endpoint martingale estimate extends the earlier fixed-radix critical-dimension model to tracked radices and to resonant shell centers.

The fundamental period can also be specified. In the choice of ε require log(1+ε)<(log a)/4. The projection of the logarithmic support onto the circle of circumference log a lies in an arc of length less than one quarter of that circle. Any further dilation period generates a subgroup of rotations that leaves this nonempty compact support invariant. An irrational rotation has a dense orbit; a nontrivial finite rotation subgroup of order q≥2 has an orbit containing two points at circular distance at least one third of the circumference. Neither orbit fits in that arc. Hence the full group of critical dilation periods is exactly a^ℤ. A further dilation period for any one normalized h-tuple cumulative would transfer to µ by the positive Laplace root, so its fundamental factor is also exactly a.

The finite alphabet argument also applies to any finite list of algebraic barycentric equations Σ_i λ_i x_i=y, with positive coefficients summing to one. The field norm bounds nonzero coordinate combinations after clearing denominators, and strict convexity of the squared Euclidean norm forces all coordinate vectors to coincide in any zero combination. The ternary version suffices for the signed tangent construction.

Together the discrete oscillation theorem and the continuum family distinguish two quantifiers. Each prescribed lower mass c excludes a neighborhood of 1 by an explicit estimate. At every individual a>1 there exists a model, with a lower mass depending on a, for which the single-factor test vanishes identically. This realizes every possible period in the continuum tests, while the integer liminf conjecture remains open.

Related constructions of large Fourier-dimension sets avoiding rational and particular irrational linear patterns appear in Y. Liang and M. Pramanik, *Fourier dimension and avoidance of linear patterns*, arXiv:2006.10941, Theorems 1.5, 1.7 and 1.8. Their paper and Shmerkin’s Theorem 2.1 provide context for the digit construction. The algebraic weighted gap and the simultaneous geometric shell sum are proved above.

The companion checks/verify_short_period_tangents.js independently enumerates 19,682 and 531,440 digit-difference intervals, checks 52,272 algebraic power triples exactly, tracks 60,000 variable-radix levels, and checks 46,620 nonconstant golden-ratio convex triples from a tested 36-site algebraic sphere, including all source repetitions. The Fourier and limiting constructions are analytic.
