# Two arbitrary varying rank-two mesh geometries: a uniform distance bound

Erdos661 / w32. Ordinary proof. No Lean checker receipt and no claim to settle unrestricted plane point sets. This removes the common-mesh assumption of audit/dense-varying-lattice-two-color-sieve.md, math-work blob 3916ef0b93acc0334a25db5e5044df06367801a9. It uses the explicitly proved block Fourier sieve of blob b324a486465ccd6ec621349a12708731ffaa2183 and the uniform quadratic-character tail and elementary class bound of that predecessor.

## 1. Theorem and rational modeling

Fix δ>0. Let X,Y⊂{0,…,T−1}² have cardinalities a,b≥δT². Let Φ_A,Φ_B:R²→R² be ANY invertible real linear maps, independent of one another, and τ∈R² ANY translation. The actual distance set between
    A=Φ_A(X),       B=τ+Φ_B(Y)
has size at least c(δ) T²/√log(2T). Both meshes, their relative rotation/shear/scale and translation may change arbitrarily with T. There are no assumptions on agreement between the bases, bounded physical diameter or discriminants. Only index density is required. The statement excludes, for example, any attempt to obtain a balanced little-o using arbitrary fixed-positive-density subsets of two proper rank-two planar progressions with side lengths O(√n), even when the two progressions are chosen entirely independently. It does not exclude genuinely sparse or higher-rank constructions. Rank-one physical clouds with sufficiently many distinct points are themselves easy, since a circle meets a line in at most two points.

Let k be the number of cross distances. If k≥a/4 then the theorem is immediate. Otherwise EVERY pin in B has a circle through at least five distinct points of A. From one such circle, the five-point conic argument in §2 of the predecessor supplies integers A₀,B₀,C₀ of height O(T^8), A₀>0, such that Q(x,y)=A₀x²+B₀xy+C₀y² is proportional to |Φ_A(x,y)|². Put Δ=4A₀C₀−B₀²>0, K=Q(√(−Δ)), D=|disc K|≤4Δ≪T^16, and ψ(i,j)=2A₀i+(B₀+√(−Δ))j. Its squared absolute value is 4A₀Q(i,j). Thus Φ_A-index squared distances are a single common multiple of squared norms after applying ψ.

In the Φ_A coordinates, EVERY pin in B is rational with numerators and denominators of polynomially bounded height T^C with a universal C. Indeed use three noncollinear same-radius points from X for that pin and solve the two linear bisector equations with the common integral Gram of Q. The matrix entries are O(T^9), the right sides O(T^10), and all Cramer minors are polynomially bounded (integer denominators are nonzero). For large T in terms of δ, the indices Y contain three noncollinear points: a line in the index square has O(T) integer points. On these three indices the values of the real affine map
    y ↦ Φ_A⁻¹(τ)+Φ_A⁻¹Φ_B(y)=s+Sy
are therefore rational of bounded universal polynomial height. Inverting their 3-by-3 interpolation matrix shows s and the invertible S are rational with numerator/denominator sizes at most T^C for a possibly larger universal exponent. No simultaneous denominator for *all* pins need be taken; these three already recover the entire affine map.

Clear these finitely many rational denominators by an integer L≤C T^C. Inside Z² form Γ=L Z²+LS Z². It contains L Z², has index at most L² and an integral Hermite basis matrix E with entries polynomially bounded in T. Let P=E⁻¹L Id and R=E⁻¹ LS, nonsingular integer matrices, so
    P Z²+R Z²=Z²,        J_P=|det P|,   J_R=|det R|,   J=max(J_P,J_R).
Indices and matrix entries are of universal polynomial height. A physical displacement is represented, up to a fixed common similarity, by
    t=P x−R y  (the difference index in Γ coordinates),
    w=d+g₁t₁+g₂t₂,       d=−ψ(Ls),       g_j=ψ(column_j E).
The map t↦w is injective, w∈O_K, and for every pair x,y in the FULL two index squares |w|²≤C T^C with a universal constant/exponent. This follows either from the polynomial-height matrices or directly from ψ(Lx−LSy−Ls). Let H=(d,g₁,g₂); for w≠0 the positive integer label n(w)=N((w)H⁻¹)=|w|²/NH equals a single fixed positive multiple of the squared distance. At a split prime ideal λ, write its normalized valuation as v_λ((w)H⁻¹). Relative to t∈Z², the event v_λ≥j is absent or ONE linear congruence of uniform density p^(−j) and scalar period p^j, by the local minimum-valuation argument of the predecessor. For each scalar modulus, (x,y)↦Px−Ry is surjective on the corresponding pairs of residue groups because PZ²+RZ²=Z². Thus these same local densities hold for the full FOUR independent integer-coordinate variables. No assumption of independence of the two conjugate prime ideals at one p is used.

## 2. Multiplicity of a vector and the large-index shortcut

For fixed t, an integer y that can occur must lie in one coset of ker(y↦Ry mod PZ²). Surjectivity onto Z²/PZ² gives this kernel index J_P. A fixed y then determines x uniquely. Similarly the allowed x lie in one coset of an index-J_R lattice. The number of points of ANY index-I sublattice coset in a coordinate T-square is O(T²/I+T+1): its horizontal Hermite basis strides h,k satisfy hk=I; count at most (T/h+1)(T/k+1) points. Hence every vector difference has pair multiplicity
    M_pair ≤ C(T+T²/J).                                                 (2.1)

For arbitrary n(w)≤T^C, at most 6τ(n(w))≤T^o(1) different w share its label: ideals (w)H⁻¹ of that norm number at most τ and units contribute at most six. This divisor bound follows from log τ(N)≤(log2+o(1))log N/loglog N (elementary proof in audit/near-balanced-gaussian-norm-divisibility.md, §5); it is uniform for all positive N≤T^C. A possible zero label represents just one vector. Thus if J≥T^κ for any fixed 0<κ<1, the ab pairs give k≳_δ T^(2+κ−o(1)), already stronger than required. Use below a fixed small absolute κ chosen AFTER the high-sieve exponent η in §3, then restrict to J<T^κ. This also ensures M_pair≪T²/J.

## 3. Fourier mixing with different coordinate matrices

Use the same high split-prime random tests and block W⁻≤F≤W⁺ on t with p between Z and Y₁=T^η. Fix the absolute η so each monomial's scalar period and every supported character's denominator is ≤T^(1/16). Write V=∏(1−g_p) for the finite density. Then Ŵ⁻(0)≥V/2, Ŵ⁺(0)≤2V, and nontrivial Fourier coefficients of W⁻ have absolute value ≤C V/Z for Z above an absolute constant. These hold directly in common-sum coordinates t; affine tests still have period p² and g_p≤2/p.

One cannot assume the two sets have the same character frequencies after changing bases. At frequency θ in common-sum coordinates the two point sums are S_X(Pᵀθ) and S_Y(Rᵀθ). Each image has denominator ≤T^(1/16). Once repetitions are removed, its distinct frequencies have the same separation on the standard coordinate torus as in the original large sieve. The kernel of Pᵀ on (R/Z)² has exactly J_P elements by Smith normal form, so each image frequency can occur at most J_P times over the entire support; similarly the other side has multiplicity ≤J_R. Applying the standard two-dimensional spacing bound to each distinct image set and Cauchy–Schwarz to the common index θ gives
    Σ_{θ} |S_X(Pᵀθ) S_Y(Rᵀθ)| ≤ C T² √(ab J_P J_R).
In particular there is no unrecorded factor involving matrix heights or the many possible conductors. Fourier inversion yields
    Σ_{x∈X,y∈Y} F(Px−Ry) ≥ Vab/2−C(V/Z)T²√(ab J_P J_R).
Choose an absolute C₁ sufficiently large, and set
    Z=max(D^c, C₁ J/δ),
with c>0 small in terms of δ below. Then Z≥C₁√(J_PJ_R)/δ gives a deterministic lower bound Vab/3. Subtract ≤M_pair possible zero-vector pairs when needed, negligible since V≫1/log²T.

Choose κ and c sufficiently small that Z≤T^(u/10) and Z<Y₁/2 eventually for u=1/16: for example any κ<min(η/4,u/40), followed by c<min(η,u/10)/1000, suffices for D≪T^16 and J<T^κ. Decrease c further in §4. For the primitive quadratic character attached to D, since Z≥max(3,D^c), the one-sided Hadamard log-derivative bound in §4 of the predecessor holds directly with O(log D/log Z)=O_c(1). For all D, including bounded D, it gives
    E V ≥∏_{Z<p<Y₁,split}(1−1/p−1/p²) ≫_c √(log Z/log T).            (3.1)
The inequality uses the union bound at each pair of conjugate ideals; the expectation factorizes across distinct rational primes. All constants are independent of the two varying lattice meshes.


## 4. Whole-box upper control of small split valuations

For w≠0 write v_λ=v_λ((w)H⁻¹), and let N=n(w). On the complete pairs of index squares B_T×B_T, for the fixed deterministic high test choices F, one has the two weighted estimates
    Σ_{x,y∈B_T,w≠0} F(Px−Ry) Σ_{p≤Z,split,λ|p} v_λ log p
         ≤ C T⁴ V log(2Z) + o(T⁴V),                                    (4.1)
    Σ_{x,y∈B_T,w≠0} F(Px−Ry) Σ_{p≤Z,split,λ|p} v_λ
         ≤ C T⁴ V [1+loglog(3Z)] + o(T⁴V).                             (4.2)
These sums over the full four index variables dominate the corresponding sums over arbitrary X×Y, since F and the valuation factors are nonnegative. The leading constants are absolute and the o-errors are uniform once the universal polynomial-height exponent is fixed. Here the factor compared with ab is at most 1/δ², as opposed to the sharper single-mesh two-index box estimate.

To verify them, repeat the weighted Markov calculation with the upper, pointwise nonnegative product W⁺. Its expansion has ≤1+T^(1/16) signed [0,1]-valued monomials, each of scalar period ≤T^(1/16); their signed total mean is ≤2V. For each small λ use j≤j_p=ceil(u log T/log p), hence p^j≤T^u Z. An active λ^j event has density p^(−j) jointly independent of every high monomial because the small and high scalar moduli are coprime, and because [P −R] is surjective on common-sum index residues at EVERY modulus. For a [0,1]-valued function on four coordinates of scalar period h≤T, direct cell counting in B_T×B_T gives sum T⁴·mean+O(T³h) uniformly (expand (T/h+O(1))⁴ and sum over h⁴ classes). The joint period here is ≤T^(1/16)T^u Z. Summing the signed monomial discrepancies gives
    Σ_{x,y∈B_T} W⁺(Px−Ry) 1_{v_λ≥j} ≤ 2 T⁴V/p^j + O(T^(7/2)).
The same inequality is valid for an inactive λ with event empty. Zero numerators can only enlarge this upper bound through the congruence convention. For nonzero w, v_λ≤C log(2T)/log p. Bound valuation beyond j_p using this ceiling times the event at j_p, whose density is ≤T^(−u). With log-p weights the main sum over ordinary exponents is O(T⁴V Σ_{p≤Z}log p/(p−1))=O(T⁴V log(2Z)); with weight 1 it is O(T⁴V[1+loglog(3Z)]). In both cases the extra tails contribute O(T⁴V Z log(2T)/T^u)=o(T⁴V) and the discrepancies sum to O(T^(7/2) Z log(2T))=o(T⁴V), by Z≤T^(1/160), V≫1/log²T. This proves (4.1)–(4.2).

Use two cases, deliberately separating the class cutoff from the relative-index penalty.

**If Z=D^c≥C₁J/δ:** choose c small enough that the loss from (4.1), divided by (log D)/4, is ≤Vab/8. This is possible because (log(2Z))/log D≤2c when Z≥C₁J/δ>2 and T⁴/(ab)≤1/δ². Thus after discarding zero differences there remains deterministic survival weight ≫Vab in pairs whose full small-split ideal norm
    m₀=∏_{p≤Z,split} p^v_p(N)
is at most D^(1/4)<√D/2 (enlarge C₁ if necessary). In the fixed ideal class [H]⁻¹, fixing the outside ideal allocations leaves at most one such small allocation: two small ideals I,J of norm m₀ in the same class give principal I J̄ with generator of absolute value m₀<√D/2; that generator is a rational integer ±m₀, hence I=J. Consequently the number of w in each such shell is ≤6∏_{p>Z,split}(1+v_p(N)). The random high test comparison and the bounded contribution above Y₁ show, after averaging, reciprocal shell weight ≫_δ ab √(log Z/log T).

**If Z=C₁J/δ>D^c:** use (4.2), discarding at most Vab/8 weight of pairs whose TOTAL (unweighted) small split exponent sum exceeds
    L=C₂δ^(−2)[1+loglog(3Z)]
for a sufficiently large absolute C₂. On the remaining pairs the small-prime part of the ordinary ideal-count upper for each shell is ≤2^L≤C_δ(log(3Z))^Cδ, where Cδ denotes a finite exponent depending only on δ. No class uniqueness or discriminant restriction is needed for these retained pairs. Averaging the high tests again gives reciprocal shell weight at least
    c_δ ab √(log Z/log T) / (log(3Z))^Cδ.
In both cases the high-test probability is at most 2^(−Σ_{Z<p<Y₁,split}v_p(N)) pointwise in a fixed w, and the total large-split exponent beyond Y₁ is O(1/η) by the polynomial height bound. Thus using the reciprocal of the shell UPPER bound as a weight gives the stated inequalities in the correct direction. Small-part conditions depend only on N, so a shell cannot include points failing those conditions while its upper bound was being improved.

## 5. Conclusion and a structural necessity at the grid scale

Divide the pair reciprocal shell weight by M_pair to bound the number k of distinct positive distance values, since each admissible common-sum vector index has at most M_pair pair representations. For J<T^κ, use M_pair≪T²/J and ab≥δ²T⁴. In the first case above one gets
    k ≫_δ T² J √(log(2D)/log(2T)).
In the second case one gets
    k ≫_δ [T²/√log(2T)] · J√log(2J)/(log(3J))^Cδ.
For fixed δ this last J-dependent factor has a strictly positive minimum on J≥1, and tends to infinity as J→∞. For J≥T^κ the earlier divisor/multiplicity estimate is already stronger by a power of T. This proves the uniform theorem, absorbing the finitely many small T into c(δ).

It also gives a useful necessary condition for near-minimizers in this model. If along a sequence T→∞ one has k=O(T²/√log T) at fixed δ, both mesh coordinate spans must be rationally commensurable in the five-point model, the relative lattice index J stays bounded, and the fundamental discriminant D stays bounded. Indeed the linear alternative is then impossible for large T; every unbounded subsequence of J gains a diverging factor in either case or a power at large J. If J is bounded but D unbounded the first case eventually applies and wins √log D. This does NOT bound all suborder conductors, basis shears, or all possible masks, and it is not a structural theorem for unstructured plane point sets.

The rational inter-mesh affine normalization, exact kernel indices, finite torus frequency multiplicities, four-dimensional full-box independence and errors, and payment of the small logarithmic loss by J were independently checked in ordinary mathematics by claim_audit. The character-tail and full-ideal uniqueness were checked in the predecessor source. The present theorem uses those analytic arguments; it is not part of the previously compiled 238-declaration modular Lean proof.
