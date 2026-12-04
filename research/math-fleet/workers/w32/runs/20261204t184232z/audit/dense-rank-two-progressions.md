# Dense balanced subsets of two arbitrary rank-two progressions

Worker w32 / Erdos661.erdos_661. Ordinary proof, not Lean-verified. This completes the variable two-mesh model by allowing arbitrary rectangular index side lengths. No conclusion is asserted for arbitrary subsets of rank-two progressions whose density tends to zero, higher-rank progressions, or unstructured point sets.

## Result

Let δ>0 be fixed. Suppose two n-point colors A,B are each contained in a planar rank-two arithmetic progression of at most n/δ positions:
    A ⊂ a₀+{i u+j v:0≤i<U,0≤j<V},
    B ⊂ b₀+{r s+t z:0≤r<R,0≤t<S}.
All caps are integers, bases and translations can be chosen independently, and nothing is fixed as n increases except δ. For linearly independent real bases the progressions are proper. Then the actual cross-distance palette satisfies
    |Δ(A,B)| ≫_δ n/√log(2n).                                           (1)
If a progression is physically collinear but contains n distinct selected points, it itself gives at least n/2 distances at any opposing pin. The same conclusions hold, with changed constants, when the two selected cardinalities are between fixed positive multiples of n and their densities are bounded below.

A further necessary condition is that any sequence attaining O(n/√log n) in this model has log(min side)/log(max side)→1 separately for both index rectangles. For genuinely two-dimensional near-minimizers with polynomially comparable sides, the rational commensurability, bounded relative lattice indices and bounded imaginary quadratic fundamental discriminant conclusions of the preceding two-mesh result also persist. No classification of all conductors or of the masks themselves is claimed.

## 1. Thin-index rectangles are uniformly linear at ANY actual pin

Consider any one of the meshes with U≥V≥1, n≥δUV, and pin at ANY real point. For each fixed ε>0 we claim that when V≤U^(1−ε) the pin sees ≫_(δ,ε)n distances. If every circle centered at the pin contains at most four mesh points from the selected mask this is immediate. Otherwise the five-point argument of audit/dense-varying-lattice-two-color-sieve.md (§2, blob 3916ef0b93acc0334a25db5e5044df06367801a9) gives a positive multiple of the physical squared-distance function, up to an irrelevant additive constant, as
    P(i,j)=a i²+b ij+c j²+d i+e j,
where a>0, D=4ac−b²>0 and all indicated coefficients are integers O(U^8) independent of the shape and pin. This works because the positive circle through five distinct grid points determines its defining conic uniquely; integer monomial evaluation minors bound the height, and subtracting the common radius changes only its constant term.

Complete the square in the long coordinate:
    4a P(i,j) = (2a i+b j+d)²+G(j),
    G(j)=D j²+(4ae−2bd)j−d².
For two fixed rows j,j′, equal distances require
    (X−X′)(X+X′)=G(j′)−G(j),
    X=2a i+b j+d,  X′=2a i′+b j′+d.
If the right side is nonzero, its absolute value is at most U^C for an absolute C (enlarge constants for bounded U). Each signed divisor factorization fixes X,X′, hence fixes i,i′ at most once. Thus at most 2τ(|G(j′)−G(j)|)=U^o(1) ordered pairs from these two rows collide, uniformly in all metric coefficients. This uses only the classical elementary maximal-order upper bound for the divisor function at polynomial height. If G(j′)=G(j), then j′ equals j or satisfies j+j′=−(4ae−2bd)/D. There are at most 2V ordered row pairs of these types; for each i, X=±X′ yields at most two i′, hence each such row pair contributes ≤2U ordered collisions.

Consequently the total number of ordered equal-distance point pairs on the ENTIRE index rectangle is O(UV+V² U^o(1)), which is O_ε(UV) if V≤U^(1−ε). The same upper bound applies to the selected mask's energy. Cauchy–Schwarz over the pinned-distance multiplicities gives at least n²/O_ε(UV)≳_(δ,ε)n distinct distances. D=0 is not possible for a full-rank physical mesh, and a radius-zero fiber contains at most one point.

For comparison of scope, J. Cilleruelo, A. Sheffer and M. Sharir, *On lattices, distinct distances, and the eleventh Erdős distinct distance problem*, https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/lattices2.pdf , prove a linear number for self-distances of whole U×V ordinary integer grids of polynomially unequal dimensions. The row-pair bound here treats arbitrary pins, varying metrics and positive-density submasks; no priority claim is made. The linear pinned result directly proves the log-side necessity in the statement by passing to a subsequence with any fixed ε-gap.

## 2. The remaining rectangles have four long coordinate sides

For (1), first apply §1 if either short side is ≤the square root of its long side. That gives a linear lower bound immediately. Otherwise each of the four integer side lengths lies between c_δ n^(1/3) and C_δ n^(2/3). For example U<V² and n≤UV≤n/δ imply V>n^(1/3) and U<(n/δ)^(2/3), up to harmless constants. Write T₀ for the smallest of the four lengths; it is a fixed positive power of n or larger.

We explain explicitly the required changes to audit/dense-independent-varying-lattices.md (blob 7d951bb45e964962909e4fcb6466ce06ba63f10b), whose §§1–5 give the five-point rational model, ideal-class bound, block minorant and four-index upper estimates. All local CRT statements are pointwise and unchanged. Heights in the conic and three-pin interpolation are bounded by n^C because every integer side is ≤n/δ and the original argument only uses polynomial heights. Equivalently they are T₀^O_δ(1). The change of rational bases yields the same common-sum lattice and matrices P,R with J=max(|det P|,|det R|). The case of no noncollinear triple in the second mask is excluded for large n as any line in its index rectangle has O(max side)=O_δ(n^(2/3)) points. If k≥n/4 the target is immediate.

For the high-sieve additive Fourier bound on an L₁×L₂ rectangle, use the product of the two bandlimited one-dimensional weights at scales L₁,L₂ separately. Distinct frequencies with denominators ≤T₀^(1/16) differ in at least one coordinate by ≥T₀^(−1/8), larger than either 1/L_i for large n. The squared large-sieve norm on that rectangle is O(L₁L₂) times the ℓ² input norm, uniform in aspect ratio. The bound for the second rectangle uses the same construction with its two side lengths. Thus the Fourier error from the matrix images is at most
    C(V_high/Z) √[(UV)(RS)ab J_P J_R] ≤ C(V_high/Z) (ab/δ) J,
where a=b=n, following the determinant multiplicity proof of the source. Choosing Z≥C J/δ gives the same positive main term.

For the four-index upper estimate, the full support is the product of the four integer intervals. Each scalar residue class modulo h has count
    V_box/h⁴ · (1+O(h/T₀)),       V_box=UVRS≤n²/δ²
when h≤T₀/2. Therefore any [0,1]-valued test with this period has full-box discrepancy O(V_box h/T₀) relative to V_box times its mean. With cutoffs chosen in terms of T₀, the high block polynomial has ≤1+T₀^(1/16) monomials of period ≤T₀^(1/16), small prime-power events have period ≤T₀^(1/16+1/160), and Z≤T₀^(1/160) in the bounded-index branch, exactly as in the source. Summing joint-period errors over monomials and small prime-power levels is O(V_box T₀^(−c)) for an absolute c>0 even after the log T₀ weights. This is o(V_box V_high). The moments for normalized small-prime valuations and both weighted Markov alternatives thus carry over with factor V_box/(ab)≤δ⁻². The cutoff Y=T₀^η still makes the large-prime multiplicity factor bounded, since n^O(1)=T₀^O(1). Nonzero labels have polynomially bounded integer norm. The original proof's one-sided quadratic-character tail is independent of these rectangular box shapes.

Finally, by Hermite-basis counting, the multiplicity of a fixed vector difference is ≤C_δ(n/J+n^(2/3)+1), using whichever of the two kernel indices is larger and applying the (1+L₁/h)(1+L₂/k) bound in that side's actual rectangle. For J≥T₀^κ this already gives a power gain in n using τ(n^C)≤n^o(1), since T₀≥c n^(1/3). For J<T₀^κ the bound is O_δ(n/J), as κ is a sufficiently small fixed absolute constant. Dividing the two reciprocal shell estimates of the source by this multiplicity gives exactly their n/√log n lower scale: log T₀ is between fixed positive multiples of log n, and the extra factor J/(log(3J))^Cδ stays bounded below. The diverging-factor arguments at unbounded J or fundamental discriminant still apply. This proves (1) and the associated necessary conditions.

Geometry, local arithmetic and all density hypotheses refer to the two independent rectangular rank-two progressions themselves. They do not imply an arbitrary planar point set embeds densely in such a progression. No source external to the earlier ordinary sieve is required for this extension beyond the elementary row factorization above.
