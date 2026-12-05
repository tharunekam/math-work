# Half-linear rare-distance bound for two genuine field-coordinate planes

Let A_j be a sequence of finite sets of n_j real Euclidean plane points with n_j tending to infinity. For each j, assume that A_j is contained in two similarity images of K_j², for some real subfield K_j, and that each image misses at least one site. Write R_j for the number of distinct positive distances represented by at most n_j unordered pairs. Then

    liminf R_j/n_j ≥ 1/2.

The fields, similarities and site subsets may change with j. Together with the single rational-plane inequality n≤2^R this gives divergence for every union of two rational-coordinate similarity planes, including sequences that occasionally fit in a single plane. The present note proves the stronger half-linear result in the genuinely two-copy case.

## Preliminary facts

Normalize the larger occupied copy to K(i), and write B for its b≥n/2 sites. Assign remaining sites to the secondary plane; there are c=n−b. Let s>0 be the secondary squared scale. A length whose square is outside both K and sK is globally rare if it is realized. Its edges join different copies, and no vertex can have three opposite neighbors at this distance. Three such sites would have circumcenter in their own copy via the two perpendicular bisector equations over K after normalizing the copy. Thus the length graph has maximum degree two.

For any outside pin p, B sites whose pin square is in K lie on one line. B sites whose pin square is in sK lie on one circle if s is outside K, and are covered by the same line if s∈K. To see this, extend K-linearly the zero map on K with value 1 on an outside coordinate of p. Its evaluation on the distance square gives a nonconstant affine linear equation. Separately extend the identity on K with value zero at s to get a circle equation by completing squares. These constructions and the finite inequality b≤ℓ+h+2R are detailed in two-field-coordinate-planes.md, where ℓ,h are the maximum B-occupancies of a line and circle.

Suppose towards contradiction that R≤(1/2−ε)n along some subsequence. The separate W50 incidence deductions in line-gap-count.md and positive-circle-sharp.md imply that the maximum occupancy M of any line or circle in A is o(n) along this subsequence. All subsequent estimates are along it. A change of coordinates by similarity preserves this property. If c=o(n), the finite inequality gives 2R≥b−2M=n−o(n), a contradiction. Passing to a subsequence we can thus suppose that c≥ηn for some fixed η>0.

If p has 1,p₀,p₁ linearly independent over K, the map x↦|p−x|² on K² is injective. In fact the difference of two pin squares can belong to K only when the K-coefficients of p₀,p₁ in their difference vanish, which forces the two sites to coincide. Removing at most 2M exceptional sites leaves at least b−o(n) distinct globally rare lengths, a contradiction. Thus every secondary pin has dependent coordinate classes modulo K.

## Classification of the secondary plane

Write the secondary similarity copy as T+SK(i), T=a+ib, S=c₀+id. Use W=R/K as K-vector space and take the classes of a,b,c₀,d in W. The wedge of the two coordinates of T+S(u+iv), u,v∈K, in the exterior square of W is

    a∧b + (a∧d+c₀∧b)u + (a∧c₀−d∧b)v + (c₀∧d)(u²+v²).

If one coefficient is nonzero, apply a K-linear functional on the exterior square that detects it. The vanishing locus in the secondary parameter plane lies on one line or circle, is empty or is a single point. It cannot contain c≥ηn sites when M=o(n). Thus all coefficients vanish. This implies that the classes of a,b,c₀,d span at most a single K-dimension. Indeed, if c₀=d=0 in W then a∧b=0 suffices. Otherwise write c₀=Cg,d=Dg for scalars C,D∈K not both zero and g≠0 in W. The two linear coefficients give Da−Cb,Ca+Db∈Kg; as C²+D²≠0, we have a,b∈Kg as well. Here C and D are ordinary elements of K, and no independence between them is required.

Consequently T=T₀+θT₁ and S=C₀+θC₁ with θ∈R outside K and all Tᵢ,Cᵢ∈K(i). If C₁=0, the secondary plane is a parallel translate. Otherwise choose w=−T₁/C₁, giving an intersection in K(i); translate it to zero and divide the multiplier by C₁ to obtain the two copies K(i) and (θ+β)K(i), β∈K(i).

## Parallel copies

Normalize the secondary copy to θ+K(i) by a K(i)-similarity and translation. A cross square has form (θ+h)²+v² with h,v∈K, the coordinate displacement after removing the offset. Equal squares have identical h by subtracting θ² and comparing the coefficient of θ; then their vertical coordinates agree up to sign. K-valued squares are possible for at most one horizontal h. The secondary internal squares are also K-valued.

For the two site sets X,Y⊂K², take largest elements in lexicographic order. The two translates X−max Y and max X−Y overlap only in max X−max Y, so their union has n−1 offsets. At most 2M of these offsets have the exceptional horizontal coordinate. All remaining offsets yield globally rare lengths, at most two per length. Therefore 2R≥n−1−2M.

## Intersecting copies with nonreal β

Write δ=Im β≠0. For a nonzero secondary parameter w, consider the pin p=(θ+β)w. Two primary sites x,y∈K(i) are equidistant from p precisely when they are mirror images across the line

    L_w = w(iδ+R),

apart from the trivial case x=y. To verify this, take z=x/w, z′=y/w. Their coordinates belong to K. In the equality |z−(θ+β)|²=|z′−(θ+β)|² the coefficient of θ forces Re z=Re z′. Comparing the remaining terms forces equality of imaginary parts or their reflection about δ. The nonzero pins define distinct lines L_w: equality requires w′=t w with t real and nonzero; dividing by w then gives iδ+R=itδ+R, hence t=1.

Let μ(L) count unordered distinct primary pairs for which L is the perpendicular bisector. The Lund–Petridis bisector-energy bound gives

    Σ_L μ(L)² = O(M b² + b^(5/2) sqrt(log b)) = o(n³).

There are Ω(n) distinct nonzero pin lines. Cauchy–Schwarz (or the minimum-square bound) supplies a pin with μ(L_w)=o(n). Thus its b pin squares yield b−o(n) distinct lengths. At most 2M primary sites give squares in the forbidden internal palettes; every other label is globally rare. Consequently R≥b−o(n)≥n/2−o(n).

## Intersecting copies with real multiplier

Absorb real β into θ, so the copies are K(i) and θK(i) with θ real outside K. There is a K-linear functional L on the K-span of 1,θ,θ² with L(1)=1, L(θ)=0 and u=L(θ²)≠0. If θ² lies outside the span of 1,θ, choose u=1. If θ²=u+vθ for u,v∈K, the coefficient u cannot vanish because θ≠0 and θ∉K. The square of the distance from a primary x to a secondary θw therefore has the invariant

    L(|x−θw|²) = |x|² + u |w|².

Drop the origin if present, losing at most one site. Choose a secondary pin θw₀ minimizing u|w|² among the secondary parameters and a primary pin x₀ maximizing |x|² among primary sites. The invariant from the first pin is at most |x₀|²+u|w₀|², while the invariant from the second is at least that boundary. At most M common labels can lie on the boundary, since all primary sites producing them from the first pin belong to the circle of radius |x₀|.

The field line/circle exceptions cost only O(M) sites from each pin. For the reverse pin normalize by 1/θ so that the secondary field coordinates are the primary coordinates in that application. Nonzero primary sites are outside the secondary copy and vice versa. Every other pin length is globally rare and has at most two opposite sites. The two pin palettes combined consequently contain at least (b+c)/2−O(M+1)=n/2−o(n) rare labels, the required contradiction.

## Sources and status

The bisector-energy input is B. Lund and G. Petridis, *Bisectors and pinned distances*, Theorem 2, https://arxiv.org/abs/1810.00765 . Its energy counts ordered pairs, so it upper-bounds the unordered normalization used here. The density results and their separate cited incidence and additive-combinatorics inputs are in line-gap-count.md and positive-circle-sharp.md in the W50 run root. The field-coordinate and pin-count modules provide our finite geometric infrastructure; this document is a conventional proof of the asymptotic theorem, not a Lean verification of the two incidence results or the complete half-linear argument.
