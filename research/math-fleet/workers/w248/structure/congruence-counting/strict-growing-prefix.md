# Strict growth past the injectivity radius for every sufficiently large modulus

For the original four signed generators of SL₂(Z/n), write gₙ(d) for the exact registered layerSize. Let φ=(1+√5)/2 and α=((3+√13)/2)^(1/4). For every real c with

    0 < c < c₀ = 3/(4 log α−log φ) = 4.2043222572… ,

there exists n₀(c) such that, for every n≥n₀(c) and every integer 0≤d≤c log n,

    gₙ(d+1) > gₙ(d).

In fact there is a power-saving relative error for the projective spheres compared to the integral modular spheres throughout this range. The previous elementary injectivity estimate reaches (1/log α)log n ≈3.3479437115 log n. The argument below counts identifications after injectivity can fail. It proves adjacent, original sphere inequalities at all moduli in its stated asymptotic range. The comparisons through the overall peaks and late spheres are still open.

## Counting congruence words by the sizes of integer matrix entries

Write Γ=PSL₂(Z), Qₙ=SL₂(Z/n)/{±I}, Kₙ=ker(Γ→Qₙ), and use the projected generating set s,t,t⁻¹. Choose n≥3. Every element of Kₙ has a unique integral determinant-one representative M reducing to I rather than −I. If its word length is ℓ, the operator norm of M is at most H=α^(ℓ+1). This uses only the two-by-two translation-run inequality: ∥T^k∥₂=(|k|+√(k²+4))/2 ≤ α^(|k|+1), with equality at |k|=3. It follows directly by checking k=0,1,2,3, and using the decreasing derivative of asinh(k/2) for k≥3, where 1/√(k²+4)≤1/√13<log α. A word with h rotations has at most h+1 nonempty translation runs. The rotations have norm one.

Write M=I+nX. The determinant equation gives tr X=−n det X, and therefore tr M=2−n² det X. If det X≠0 then H≥|tr M|/2≥(n²−2)/2. Every entry of X has absolute value at most Y=(H+1)/n. The integer k=det X has |k|≤2Y/n. Since H is now at least a constant times n², there are at most O(H/n²) possibilities for k, and Y=O(H/n).

For each k≠0, put X=[[a,b],[c,d]]. There are O(Y) choices for a and then d=−nk−a is fixed. When ad−k≠0, the equation bc=ad−k gives at most 2τ(|ad−k|) choices for the ordered signed factor pair: choosing a signed divisor b uniquely determines c. Since |ad−k|=O(Y²), the elementary divisor estimate τ(m)≤Cε m^ε gives Oε(Y^ε) choices on adjusting ε. When ad−k=0, there are at most two possible a, since a(−nk−a)=k is a nonzero quadratic equation. For each of them bc=0 gives O(Y) choices under the entry bounds. This includes diagonal and triangular cases. Thus, for any ε>0, the number of these elements of length ℓ is at most

    Cε H^(2+ε)/n³.

The displayed estimate also holds when H is below the threshold, since then there are no such matrices. It is an upper bound that counts all integer matrices in the box, regardless of how many actually have the specified word length.

The remaining nonidentity possibility k=0 is unipotent. An integral determinant-one matrix with trace two is conjugate over SL₂(Z) to Tᵐ: extend a primitive fixed vector to a unimodular basis. Because all entries of M−I are divisible by n, this integral change of basis implies n divides m. The translation has stable word length |m|, since |tʲ|=|j| in Γ. For example the alternating free-product form (s·st)ʲ and the hexagon distance recurrence in scalar-escape-seven.md give this equality directly. Stable length is invariant under conjugation and at most the word length, hence ℓ≥n. No nonidentity unipotent therefore contributes to a comparison with 2r<n. There is no omitted elliptic case: tr M=2 when k=0, and already |tr M|≥n²−2 when k≠0.

## Ball identifications and consecutive spheres

The graph of Γ is hyperbolic and its ball cardinality is at most Cφʳ, as follows from the tree of hexagons and the exact Fibonacci growth series in the predecessor work. In any δ-thin Cayley graph with this volume bound, for a vertex k of length ℓ≤2r,

    |B(1,r) ∩ B(k,r)| ≤ C′ φ^(r−ℓ/2).

To see this, choose a midpoint of a geodesic [1,k]. In the triangle joining 1,k,x for x in the intersection, the midpoint is within δ of [1,x] or [k,x]. Its distance from x is then at most r−ℓ/2+2δ+1. All such x belong to a single ball about that fixed midpoint.

Two integral elements x,y in B(1,r) with the same image have y=kx for some k∈Kₙ of length ℓ≤2r. For fixed k the number of choices is the cardinality of B(1,r)∩B(k⁻¹,r). Let L(r) be the ball cardinality lost under projection to Qₙ. Counting ordered distinct pairs upper-bounds that loss. For 2r<n, summing the preceding integer and geometric bounds gives

    0 ≤ L(r) ≤ Cε φʳ n^(−3) Σ_{1≤ℓ≤2r} (α^(2+ε)/√φ)^ℓ
              ≤ C′ε n^(−3) α^((4+2ε)r).

Here α²/√φ>1. If the integral projected sphere size is h∞(r) and the finite one is hₙ(r), then 0≤h∞(r)−hₙ(r)≤L(r). Indeed the ball deficit is increasing: every newly reached finite vertex has a shortest word of length r whose integral endpoint is newly reached at r. Subtract the two ball cardinalities at consecutive radii.

Choose c<c′<c₀ and ε sufficiently small that c′((4+2ε)log α−log φ)<3. There is η>0 such that uniformly at all integer r≤c′ log n, for n large enough,

    0 ≤ h∞(r)−hₙ(r) ≤ C φʳ n^(−η).

The integral series is (1+2x+2x²+x³)/(1−x−x²). In particular h∞(r+1)−h∞(r) is bounded below by a positive constant times φʳ for all sufficiently large r. Applying the loss estimate at r+1 (which is ≤c′ log n for r≤c log n and large n) gives a positive lower bound of the same order on hₙ(r+1)−hₙ(r).

Finally the signed original sphere size differs from 2hₙ(r) by an absolute constant. Here is the mechanism. A projected shortest word containing s can be lifted to both signs by switching S and S⁻¹ at that occurrence. A coset where this cannot be done must be a pure translation tʳ or t^(−r), so at most two cosets are first delayed at each r. Their delayed signed element is reached within two more steps by appending S²; the other sign already has the projected distance. Consequently −2≤gₙ(r)−2hₙ(r)≤4 at every r for n>2. The growing positive projected difference dominates this bounded correction. For the finitely many small r left over, reduction is injective on the entire signed integral ball when n is sufficiently large, and those signed spheres are strictly increasing. Alternatively one may use the exact initial signed values 1,4,11,20,32,52,84 and the same Fibonacci recurrence thereafter, from the central-sign formula over the integral group.

## Interaction with the exact scalar peaks

For n=3U_j, log n=8j log α+O(1). Thus the strict seven-step-deep local maximum z at D=8j lies inside the proved growing interval, by a margin linear in j. In fact every sphere comparison through (10.0463…−o(1))j is eventually strictly increasing, with the coefficient 8c₀ log α. At radius D the whole signed sphere grows even though this particular element has no point of larger identity distance within six generator steps. This rules out an edge-by-edge outward matching proof there, and even rules out comparing the spheres by an injection in which every source travels at most six steps.

The universal middle and tail still require a separate argument. Source dependencies are the elementary norm and infinite-growth calculations in W03 and this branch, plus the divisor bound and the thin-triangle midpoint estimate above. This is a mathematical proof, with separate ongoing Lean formalization of its components.
