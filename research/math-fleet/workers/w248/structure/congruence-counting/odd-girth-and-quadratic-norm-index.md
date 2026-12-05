# Odd girth exceeds the sharp principal systole bound by order √log n

Let G_n be either of the original signed or projective principal Cayley graphs at level n with the registered modular marks. Put λ=(3+√13)/2, α=λ^(1/4), a=log α, and J(n)=2 arcosh(n/2)/a. Even levels are bipartite. At odd levels write h(n) for the odd girth (finite since T^n=1). For all sufficiently large odd n,

    h(n) ≥ J(n) + √(J(n)/21) − 44.

In particular liminf (h(n)−J(n))/√(log n) ≥ √(2/(21a)) = 0.5646696… . The induced marked ball around every vertex is bipartite for all integral radii satisfying 2r+1<J(n)+√(J(n)/21)−44, including levels at which even identifications already change the ball. For every fixed C, all sufficiently large principal levels having shortest relation length at most J(n)+C have **even shortest length**. The same holds for any tolerance o(√log n). The exact first radius where either signed or projective ball loses injectivity is then half that shortest length.

A stronger arithmetic obstruction underlies the parity result. Let W be any marked integral word of length ℓ which is cyclically reduced in the projective alphabet (no adjacent rotations or inverse translations) representing a hyperbolic matrix W≡εI mod n, ε=±1. Put D=ℓ−J(n)≥0 and E=(W−εI)/n. If

    ℓ > 21D²+1821D+80,

then E is equivalent by left and right integral unimodular matrices to uI+v B for some integers u,v and B=[[3,1],[1,0]]. Its determinant has absolute value |u²+3uv−v²|. After dividing the matrix by the gcd of its entries, its determinant in absolute value is a **primitive value of the same quadratic norm form**. In particular that primitive determinant is odd, and no odd prime inert in Q(√13) divides it. These statements apply to shortest words at every level whose surplus is o(√log n). They restrict the index of the actual principal relation, not only its real trace.

The independent exact breadth-first replay finds signed and projective odd girths 29, 33, 35, 39, 43 and 47 at levels 41, 63, 71, 119, 205 and 393 respectively. In particular at level 119 the first signed ball loss is already at radius 16, but the induced balls remain bipartite through radius 18. At 393 those two radii are 20 and 22 respectively. The replay also checks the eight optimal integral transports and the strict constants by integer arithmetic.

## Word defect bounds the exceptional marks

Use U_e(k)=T^(ek)S for k≥1 and e=±1. A cyclically reduced nonparabolic shortest spelling consists of these translation runs round a circle. In the signed group we may choose a single representative S for each projective rotation, changing only the scalar ε if necessary. Conjugation preserves the principal condition. The length is ℓ=Σ(k+1). Square-norm diagonalization gives ‖U_e(k)‖₂=λ_k=exp(asinh(k/2)). The full principal spectral radius is at least α^J(n) as in exact-extremal-systoles-and-first-spheres.md. Thus the total multiplicative norm loss from the unconstrained upper bound α^ℓ is at most the factor α^D.

For each non-three digit, both λ_k/α^(k+1)≤α^(−1/21) and λ_k/α^(k+1)≤α^(−(k+1)/70) hold. The checker isolates the positive roots of x²−kx−1 for k=1,…,5 and verifies these inequalities at k=1,2,4. For k≥4 concavity of asinh(k/2) gives λ_(k+1)/λ_k≤λ₅/λ₄<α^(69/70), which propagates both inequalities. Two consecutive digits three with the same sign have product norm at most √83, by the squared Frobenius norm computation. After division by λ² this costs a factor at most both α^(−2/21) and α^(−8/70).

Take a maximal disjoint matching of equal-sign joins between two threes. Mark all the letters of each incident digit and every non-three digit, including their respective rotations. Let b be the number of matched joins and t the number of non-three digits. Regrouping the disjoint factors cyclically and bounding the spectral radius by operator norm gives at most 70D marked positions in all and t+2b≤21D marked digits. Once they are removed, all surviving intervals are pieces of the eight-letter periodic optimal word T³ S T⁻³ S, or its phase shifts. A surviving run of threes with a remaining bad join would contradict maximality of the matching. The case of an entirely unmarked circle consists solely of alternating threes, has length divisible by eight, and is covered directly in the arithmetic proof below.

## Opposite half cuts give a bounded integral matrix

Let h=⌊ℓ/2⌋. Label the individual cyclic letters g_i in SL₂(Z) with the fixed choice of S above. For each starting cut i let P_i be the first h letters and Q_i the complementary ℓ−h letters, so P_i Q_i is conjugate to W. Put

    H_i = (Q_i−ε P_i⁻¹)/n.

These matrices are integral. They all have the same Smith invariants as E because P_i H_i=(P_iQ_i−εI)/n is an integral unimodular conjugate of E. Moving both cuts one letter gives the exact update H_(i+1)=g_(i+h)⁻¹ H_i g_i. The run norm bound for arbitrary linear words of length j is α^(j+1) (apply the cyclic run estimate to blocks and allow one boundary translation). Since a determinant-one matrix has the same operator norm as its inverse, we obtain the bound uniform in the cut

    ‖H_i‖₂ ≤ 2 α^((ℓ+3)/2)/n ≤ 2 α^((D+3)/2) = H.

The last inequality uses α^(J(n)/2)=(n+√(n²−4))/2 < n. It is important here that the half-cut matrices are integral and uniformly small even while W grows.

## A long pair of optimal intervals forces an exact intertwining

On the entire marked circle remove both the exceptional positions and their shifts by −h. If the marked set is nonempty, the remaining common clean intervals have total length at least ℓ−140D and number at most 42D+2. This follows by realizing the removed sets as unions of at most 2(t+2b) cyclic intervals. In a clean interval of m₀ letters choose 16r consecutive letters with r=⌊m₀/16⌋ and start the argument at their middle cut i. The length-eight products for the forward and opposite tracks repeat on both sides. With a common minus sign absorbed call these matrices U and V. Each is an integral cyclic conjugate of M=B² of trace 11. Their two positive eigenvalues are ρ=λ² and ρ⁻¹. Transporting the cut r periods forward and backward gives, exactly,

    H_(i+8j) = V^(−j) H_i U^j          (−r≤j≤r).

Assume VH_i≠H_iU. The commutator difference is a nonzero integral matrix so its norm is at least one. Let P_±(U) and P_±(V) be the two spectral projections. Their norms are at most 4: each U or V is one of eight fixed integer matrices with Frobenius norm below 16, and use P₊(U)=(U−ρ⁻¹I)/(ρ−ρ⁻¹) and its complement formula. The difference VH_i−H_iU is (ρ−ρ⁻¹) times the difference of the two off-diagonal pieces P₊(V)H_iP₋(U) and P₋(V)H_iP₊(U). One therefore has norm ≥1/[2(ρ−ρ⁻¹)]. In one of the two directions this piece is multiplied by ρ^(2r). On that endpoint it is obtained by applying projections to a matrix of norm at most H, and hence has norm at most 16H. It follows that

    ρ^(2r) ≤ 32(ρ−ρ⁻¹)H < 704 α^((D+3)/2).

Since log ρ=8a and log(704)/a<22, this implies m₀<16r+16<D/2+40. Thus if no clean middle cut intertwines, the full length satisfies

    ℓ ≤ 140D+(42D+2)(D/2+40)
      = 21D²+1821D+80.

This covers short intervals with r=0 as well. In the completely unmarked case the entire circle is periodic, so the cut transport can be iterated arbitrarily many periods with bounded H_i and the same two matrices. The off-diagonal argument forces an exact intertwining. For a cyclic word begun at an arbitrary cut, conjugate to a run boundary first. Returning to the original E does not affect its Smith invariants.

## Integral arithmetic and odd closed walks

When the stated inequality on ℓ holds, choose a cut with VH_i=H_iU. The length-eight matrices U,V are conjugates of M by integral unimodular matrices: shifting the periodic word by one mark effects conjugation by that mark, and reversing the initial translation sign is a shift by four. If U=C M C⁻¹ and V=F M F⁻¹ then F⁻¹ H_i C commutes with M. Since M=3B+I, this is the same as commuting with B over Z. Solving the four coordinate equations gives precisely uI+vB=[[u+3v,v],[v,u]]. Its entries have gcd gcd(u,v), and its determinant is u²+3uv−v². This proves the stronger arithmetic conclusion. Modulo two the primitive norm form takes value one on each of the three nonzero pairs. At any odd prime inert in the quadratic field, x²−3x−1 is irreducible modulo that prime, and a nonzero element of the resulting quadratic field has nonzero norm. Hence that prime likewise cannot divide the primitive determinant.

Now suppose there is an odd principal walk and choose a shortest one, projectively if desired. Its integral lift can never be a scalar because the reductions of S and T in SL₂(F₂) are transpositions on the three nonzero vectors. That same sign homomorphism makes even levels bipartite and forces n odd here. The odd word W is a transposition modulo two, so W−εI has rank exactly one there. As n is odd, E has exactly that rank too. No integral matrix equivalent to uI+vB can have rank one over F₂, because the latter is multiplication by a scalar in F₄. Thus a hyperbolic shortest odd word must satisfy ℓ≤21D²+1821D+80. Subtracting D gives J(n)≤21D²+1820D+80≤21(D+44)². The odd girth bound follows. For an elliptic lift the principal trace divisibility excludes all noncentral possibilities at large n. For a nonidentity parabolic the length is at least n, which exceeds the asserted bound eventually. The signed graph has the same lower bound by projection, or by the identical reduction-modulo-two argument.

A shortest odd closed walk in a graph contains an odd cycle. Inside an induced ball of radius r, a failure of bipartiteness gives an edge whose endpoints have the same breadth-first parity, yielding an odd closed walk of length at most 2r+1. This proves the assertion about entire original balls. If the overall shortest nonidentity integral kernel relation is even of length 2L, then balls through L−1 inject, while splitting a geodesic shortest relation gives distinct radius-L endpoints identifying in the finite group. This gives the claimed first changed rank independently of any further cycles.
