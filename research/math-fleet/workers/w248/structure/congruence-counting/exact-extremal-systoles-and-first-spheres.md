# Exact first loss for an infinite family of original signed spheres

Write Γ=PSL₂(ℤ) with s,t,t⁻¹ the registered projective marks, and use S,S⁻¹,T,T⁻¹ on the signed integral group and its reductions. Put λ=(3+√13)/2, α=λ^(1/4), M=[[10,3],[3,1]], ρ=λ². For j≥2 set n_j=tr(M^j). These are principal levels 119, 1298, 14159, … (start with n₀=2,n₁=11 and use n_(j+2)=11n_(j+1)−n_j).

For each n_j the nontrivial projective congruence kernel has shortest marked length exactly 16j. The signed integral kernel has the same shortest length. Reduction preserves both complete integral balls through radius 8j−1. At radius 8j there are **exactly four** projective identifications and **exactly eight** signed identifications (each a pair, all other points are singletons). In particular

    g_(n_j)(8j)=g_∞(8j)−8,

for the exact sphere size of the registered problem. The four projective pairs, and their two signed lifts each, are determined explicitly below. At level 119 the first changed original signed sphere has 10,328 rather than 10,336 points. At level 1298 the two exact sizes at radius 24 are 485,564 and 485,572; the standalone BFS independently reproduces both cases.

There is also a sharp all-level real bound. For every n≥32 the shortest projective or signed principal kernel length is at least

    J(n)=2 arcosh(n/2) / log α.

**Equality with this real number occurs precisely at the levels n_j, j≥2.** More generally every sufficiently large positive integer L occurs as the very first radius at which an integral ball identification appears, at an explicit principal modulus with projective and signed shortest kernel length 2L.

## Spectral radius gives the finite sharp lower bound

If an integral projective word has marked length m, its norm is at most α^(m+1), by the sharp translation-run norm estimate. Applying the estimate to powers and taking m-th growth rates gives ρ(W)≤α^length(W) for every word, with no additive letter loss. Here ρ is spectral radius; take powers numbered k→∞ with length(W^k)≤k length(W).

Choose the signed representative of a principal-kernel element which reduces to I. In the hyperbolic case n² divides tr W−2, so |tr W|≥n²−2. Since determinant one gives |tr W|=ρ(W)+ρ(W)⁻¹, and (e^(2 arcosh(n/2))+e^(−2 arcosh(n/2)))=n²−2, the asserted lower bound follows. A nonidentity parabolic requires length at least n by the primitive integral fixed-vector argument of strict-growing-prefix.md. An elliptic cannot meet the trace condition for n≥3. For n≥32, n>2 log(n)/log α>J(n) (monotonicity of n/log n). A signed kernel element projects to a nontrivial projective kernel element for n>2 unless it is the integral identity. These arguments apply the bound to both markings.

## Rigidity at equality

Take any shortest projective spelling of a hyperbolic W with ρ(W)=α^length(W). Read the spelling cyclically. Cyclic cancellation is impossible: shortening a cyclic conjugate leaves the spectral radius fixed and contradicts the power bound. The word has at least one rotation, since a word without rotation is parabolic. Equal adjacent rotations cancel because s²=1, and a maximal translation run cannot change sign internally. Start the cyclic word at a run boundary and write it as a product of A_e(k)=T^(ek)S, k≥1, e=±1. Its length is Σ(k+1). The operator norm of A_e(k) is exp(asinh(k/2))≤α^(k+1), with equality only at k=3. Consequently all runs must have length three.

For A_e(3)=[[3e,−1],[1,0]], the top right singular line is spanned by (1,−e/λ) and the top left singular line by (1,e/λ), as direct multiplication shows; the two singular values are distinct. For the spectral radius of a cyclic product to attain the product of these norms, a real eigenvector for its dominant eigenvalue must attain equality at every successive operator, including back at the starting line. Neighboring signs therefore alternate even across the join. Thus every extremizing spelling is a cyclic shift of a repetition of the eight-letter word ttt s t⁻¹t⁻¹t⁻¹ s. The opposite choice of first sign and the reverse-inverse spellings are already cyclic shifts. Its projectively positive-trace matrix is M=C₃², C₃=[[3,1],[1,0]]. The extremizing length is 8h for a positive integer h, and |tr W|=ρ^h+ρ^(−h).

At equality in the kernel bound n²−2=|tr W|. Hence n=λ^h+λ^(−h). If h is odd the field involution λ↦−λ⁻¹ sends this positive number to its negative; it cannot be an integer. If h=2j it equals n_j. Conversely Cayley–Hamilton for the determinant-one matrix M^j gives M^(2j)+I=n_j M^j. This produces a projective kernel point at length at most 16j, exactly the real lower bound J(n_j). In the signed integral group switch one rotation from S to S⁻¹ in the spelling if needed to obtain the representative reducing to +I, at the identical length. This proves both the sharpness and its classification.

## All first collisions

Let r=8j. A nontrivial identification of two integral projective ball elements x,y has |xy⁻¹|≥2r. Thus both lengths are r, and concatenating any geodesic to x with the inverse of any geodesic to y gives an extremizing cyclic spelling of length 2r. Its two halves repeat the same eight-letter cyclic shift j times. Write P_i for the eight cyclic shift matrices in order from offset zero, choosing positive integral trace. The pairs must be {P_i^j,P_i^(−j)}. The eight P_i are

    (10,3;3,1), (7,9;3,4), (4,9;3,7), (1,3;3,10),
    (10,−3;−3,1), (7,−9;−3,4), (4,−9;−3,7), (1,−3;−3,10).

Inversion pairs indices i and 7−i from zero. All eight powers are distinct integrally: by Cayley–Hamilton P_i^j=U_j P_i−U_(j−1)I with U₀=0,U₁=1,U_(j+1)=11U_j−U_(j−1), so U_j>0 for j≥1. Their common trace is positive. Their residues satisfy P_i^j≡−P_i^(−j) mod n_j, and each pair actually collides projectively. The shortest-kernel bound forces their individual integral and reduced distances to be exactly r. No class of three is possible since the other endpoint of a collision is uniquely the inverse of the first.

Every displayed endpoint has a geodesic spelling with a rotation, so both integral signs are attained at the same length r. At n_j>2 only the opposite signs in an inverse pair agree as signed matrices; the two signed images of a projective element are distinct. All other projective ball classes are singleton, and two integral signs of the same matrix cannot collapse. The signed ball deficit is exactly eight, and the previous ball is unchanged, proving the signed sphere formula. In particular this counts actual first loss, not just an upper bound on possible collisions.

## Any sufficiently large prescribed first radius

Given a large integer L, let j=⌈L/8⌉ and s=8j−L∈{0,…,7}. Form an alternating-sign cyclic product U using 2j runs, with s consecutive digits 2 followed by 2j−s digits 3. The positive-trace integral matrix, up to the choice of endpoints, is C₂^s C₃^(2j−s), where C_k=[[k,1],[1,0]]; the number of factors is even. To see the marking exactly, T^k S T^(−l) S⁻¹=[[kl+1,k],[l,1]]=C_k C_l. Pair the factors. Its signed and projective lengths are at most L.

Let b be a unit positive top eigenvector of C₃, proportional to (1,1/λ). Since its other eigenvalue is −λ⁻¹,

    tr(U)/α^L → (bᵀ C₂^s b)/α^(3s)        (j→∞ at fixed s).

For s=0,…,7 the limiting ratios exceed 0.89, while α^(−1/2)<0.862. The attached integer checker verifies this strict gap by rational interval bounds. Since ρ(U)/tr(U)→1, for all large j we have ρ(U)>α^(L−1/2). Use n=tr(U). Then J(n)=2 log ρ(U)/log α>2L−1, while U²+I=nU gives a principal relation of length at most 2L in the projective and signed markings. The bound is integral, so both shortest lengths equal 2L. A geodesic spelling of such a relation can be split in half to give an actual identification of distinct length-L integral vertices; a smaller one would contradict the minimal kernel length. Its projections cannot have already occurred at a smaller radius. This proves the assertion for every L sufficiently large.

## How sparse can nearly extremizing principal levels be?

There is a stronger exceptional-set estimate right at the optimal coefficient c*=2/log α. For y≥0 with y=o(log N), the number of n in [N,2N] for which either the signed or projective kernel systole, or the distance to either signed antipodal translation, is at most c* log n+y, is at most

    exp(O((1+y) log(2+log N/(1+y)))).

In particular, for any fixed additive tolerance the exceptional count is only a power of log N. This is a count in each dyadic interval, uniform for the indicated y. The explicit sequence n_j shows exact systolic extremizers occur at arbitrarily large moduli.

For any such short endpoint W the kernel trace argument, or the separate antipodal rational-target dichotomy in ../antipodal-translation-bound.md, implies ‖W‖₂≫N². The parabolic alternatives require length ≫N. Use the positive canonical run model of typical-prefixes.md, with L'=Σ(k+1) within an absolute constant of the marked length. Since log‖W‖₂≤Σ asinh(k/2), the total digit deficit Σ[(k+1)log α−asinh(k/2)] is O(1+y). The deficit per unit cost is bounded below by a positive constant for k≠3: strictness holds for each such digit and the quotient tends to log α at infinity. Thus the total cost of all non-three runs is O(1+y). Their ordered digits have at most exp(O(1+y)) possibilities by the composition count. Interleaving them into O(log N) runs of threes costs exp(O((1+y)log(2+log N/(1+y)))) including the number of possible total runs; endpoint rotations and signs cost a constant. This bounds the total number of candidate integral endpoints W.

For a fixed such W, the kernel trace defect tr W±2 or the antipodal rational trace defect 4(tr(W M₀⁻¹)±2) is a nonzero integer divisible by n². Here M₀ is I or T^(−1/2) according to the parity, as in the antipodal proof; allow both signs. Every possible absolute defect is O(N² exp((log α)y)) by the universal word norm bound. Hence its quotient by n² has only O(exp((log α)y)) possible positive integral values, each giving at most one n. This extra factor is absorbed in the displayed exceptional estimate and needs no divisor-bound loss.

The same counting proof gives a pointwise statement at **every** modulus, in addition to the density restriction. For r≤log n/log α+y, y≥0, y=o(log n), the absolute deficits of the true signed and projective balls and spheres from their integral sizes are each at most exp(O((1+y)log(2+log n/(1+y)))). Indeed each nontrivial kernel difference of two radius-r vertices has length ℓ≤2r, satisfies the same digit-defect estimate with 2y, and has ℓ≥J(n). Its ball intersection is O(φ^(r−ℓ/2))=exp(O(1+y)) by the hyperbolic midpoint estimate in strict-growing-prefix.md. Count the integral kernel candidates as above; a projected collision has at most four signed lifts as ordered pairs and no nonidentity integral central sign collides by itself. New-sphere deficit is bounded by total ball deficit. In particular a fixed number of steps into or beyond the sharp universal injectivity threshold costs at most a fixed power of log n individual sphere elements, uniformly in n.
