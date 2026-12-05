# The first horizontal sphere at odd principal levels has a sharp square-root correction

Let n≥3 be odd. Let σₒ(n) be the least odd length of a registered signed word for the identity in SL₂(ℤ/n), using S,S⁻¹,T,T⁻¹. Let α=((3+√13)/2)^(1/4) and write b=log_α n. There are absolute constants c>0 and C such that

    σₒ(n) ≥ 2b + c√b − C                    (all odd n).
    σₒ(n) ≤ 2b + (10/√8)√b + 1               (infinitely many odd n).

The first actual signed sphere with an internal edge is at depth (σₒ(n)−1)/2. The same depth is exact in the projective quotient by {±I}. In particular even-length congruence collisions and the first loss of bipartiteness have different extremal behavior. The proof concerns the original odd levels with their registered marking. The middle and decreasing comparisons of the full unimodality problem remain open.

## The first horizontal sphere

Parity of an integral word descends to the sign of its reduction in SL₂(𝔽₂)≅S₃; both S and T act there as transpositions. Projecting any signed odd identity spelling gives a projective one. Conversely a projective identity spelling containing s can be lifted to either sign in the signed group by switching one S to S⁻¹. A pure translation spelling that gives the projective identity gives the signed identity since n>2. Thus the two odd systoles are equal. The spelling Tⁿ proves finiteness.

A shortest odd closed walk in either graph is a simple isometric cycle. If an arc of length at most half the cycle had a shorter path between its ends, joining the shortcut to each of the two arcs would give two shorter closed walks, exactly one of odd length. An odd closed walk anywhere translates to the identity in a Cayley graph. The middle edge of a shortest odd based walk therefore joins vertices both at depth (σₒ−1)/2. Conversely any horizontal edge at depth d gives an odd based walk of length 2d+1 by joining shortest paths. This also gives an exact counting formula at the first depth r. If p(x) counts shortest labeled spellings and the sum runs over horizontal undirected edges in the r-th sphere, the number of odd identity spellings of minimum length is

    2 Σ_{ {x,y} } p(x)p(y).

The center edge and both shortest paths recover the spelling uniquely. In the projective graph the rotation is counted once. All four neighbors are distinct in the signed graph for odd n>2.

## Integral lifts and norm deficit

Choose a shortest projective odd spelling and lift every rotation as S, obtaining A∈SL₂(ℤ). Fix ε=±1 such that εA≡I modulo n, and write X=(εA−I)/n. Its reduction modulo 2 is I plus a transposition of the natural two-dimensional representation over 𝔽₂. Hence X has rank exactly one modulo 2. The trace identity is

    tr(εA)=2−n² det X.

If det X≠0, it is an even nonzero integer, so |tr A|≥2n²−2 and A is hyperbolic. In the other case A is noncentral parabolic. Projectively it is an integral conjugate of Tᵏ, with n dividing k and k≠0. Its length is at least |k|. Indeed, for P∈SL₂(ℤ), every single generator step in the orbit of i after left multiplication by P changes real part by at most one: rotations fix i and |P(i±1)−P(i)|≤1 by the integral bottom-row formula. Apply this along the spelling after the inverse conjugator, so its endpoints differ horizontally by |k|. This case gives L≥n and satisfies the asserted bound after enlarging the absolute constant. It also includes pure translation words. The identity or negative identity cannot be an integral odd word.

Write L=σₒ(n) and u=L−2log_α n. Work in the hyperbolic case. A cyclic shift does not change principality or word parity. A shortest projective odd word is cyclically reduced: adjacent inverse letters could be removed, including across the join after cyclic shift. With both letter types present, it is cyclically a string of nonzero translation runs separated by rotations, with blocks TᵃS. For the Euclidean operator norm,

    ‖Tᵃ‖ = exp(asinh(|a|/2)) ≤ α^(|a|+1).

Equality occurs only for |a|=3. This is the sharp single-run estimate of the W03 length analysis. Uniformly on all other nonzero integer a the per-letter rate log‖Tᵃ‖/(|a|+1) is separated strictly below log α: it tends to zero, and the maximum is unique. For clarity the unique maximum follows by differentiating asinh(x/2)/(x+1): its derivative has the sign of (x+1)/√(x²+4)−asinh(x/2), whose derivative is −x(x+1)/(x²+4)^(3/2). The values at the integers 2,3,4 establish the discrete maximum at 3.

Mark the letters of every block whose run length is not three. Also mark both blocks of each adjacent pair of length-three runs having equal sign. Two equally signed adjacent blocks have norm strictly below α⁸: their product up to sign and reflection is [[8,3],[−3,−1]] or its transpose/reflection, with squared Frobenius norm 83, whereas α¹⁶ exceeds 100. Direct multiplication of T³S gives [[3,−1],[1,0]] and its square [[8,−3],[3,−1]], of the same Frobenius norm. From any family of offending adjacent pairs on the cyclic list one may choose a disjoint subfamily of at least one third as many (the two-block cyclic case only changes an absolute constant). Submultiplicativity bounds the losses from these disjoint pairs. Independently it bounds the total cost of all non-three blocks by their per-letter gap. Since the spectral radius of A is at least (2n²−2)/2 and at most the product of the norms of any cyclic block partition, its total logarithmic loss against αᴸ is at most u log α+O(1). Thus at most C₁(u+C₂) letters are marked. The same estimate shows u≥−C₂. Every contiguous unmarked piece follows the eight-letter periodic pattern T³ S T⁻³ S or its reflected / cyclically shifted pattern.

## Two simultaneous portions of the same cyclic spelling

Extend the lifted letter sequence periodically. Let g_t be its prefix product, g₀=I, so g_(t+L)=A g_t. Set h=⌊L/2⌋,

    P_t=g_t⁻¹g_(t+h),        Q_t=g_(t+h)⁻¹ g_(t+L),
    Y_t=g_(t+h)⁻¹ X g_t = (εQ_t−P_t⁻¹)/n.

The final identity follows from P_t Q_t=g_t⁻¹ A g_t. In particular Y_t is integral, has rank one modulo 2, and is uniformly bounded. Any linear segment of length k has norm at most α^(k+1): split at rotations, adding an end rotation if necessary. A determinant-one inverse has the same operator norm as its matrix. Consequently

    ‖Y_t‖ ≤ (α^(h+1)+α^(L−h+1))/n ≤ C₃ α^(u/2) = H.

Delete the marked positions and their translates by −h on the length-L cyclic index set. There are O(u+C₂) deleted positions, and at most O(u+C₂+1) remaining intervals. On a remaining interval both positions t and t+h run along periodic extremal patterns. Starting at any index in the interval, advance in steps of eight while both complete blocks stay inside it. The two respective block matrices U,V are constant. Each, after normalizing trace to +11, is GL₂(ℤ)-conjugate to

    B=T³(ST⁻³S⁻¹)=[[10,3],[3,1]].

Indeed a cyclic shift is integral conjugation, and reversing all translation signs is conjugation by diag(1,−1) up to the two rotation signs, which cancel. The other initial translation sign and phase are covered by these operations. The two original block matrices have trace −11 when each rotation lifts to S. Even different trace normalizations could be absorbed by changing the sign of every other Y. Write U,V for the positive-trace representatives. At the eight-letter sample points the recurrence is exactly

    Z_(j+1)=V⁻¹ Z_j U.

All Z_j are integral, singular and nonzero modulo 2, with norm bounded by H. The recurrence has no stationary term as a whole matrix: if VZ=ZU, integral unimodular changes of bases give an integral nonzero singular-mod-two matrix commuting with B. But B modulo 2 has irreducible polynomial x²+x+1. Its centralizer in M₂(𝔽₂) is the field 𝔽₄, whose nonzero matrices are invertible. This is a contradiction.

Here boundedness restricts the interval logarithmically. Put D_j=Z_(j+1)−Z_j, nonzero for every j. On real 2×2 matrices the operator Z↦V⁻¹ZU is diagonalizable, with eigenvalues 1,1,ρ,ρ⁻¹, where ρ=λ(B)²>1 and ρ+ρ⁻¹=119. Applying the operator minus the identity removes its fixed subspace, so

    D_(j+2)=119 D_(j+1)−D_j.

The recurrence itself gives a short integral bound. Each entry of D is initially at most 2H in absolute value. If every entry on an interval is at most M, then on the interval with one sample removed at each end it is at most 2M/119, by the identity 119D_j=D_(j−1)+D_(j+1). Iterate toward the center. On indices 0,…,m its middle matrix has every entry at most 2H(2/119)^⌊m/2⌋. This matrix is nonzero and integral, so some entry has absolute value at least one. Hence m=O(1+log(2+H))=O(u+C₂+1). The same bound applies to the entire clean interval, allowing the unsampled final seven letters and short intervals.

Summing over all intervals and the deleted letters yields L≤C₅(u+C₂+1)². Since u=L−2log_α n is bounded below, rearrangement gives u≥c√(log_α n)−C. The nonsingularity of B in its irreducible mod-two representation is precisely where oddness supplies an obstruction unavailable for ordinary even extremal relators.

## Infinite matching family

For each k≥1 put A_k=BᵏT. It has an odd spelling of length 8k+1, and reduction modulo 2 is a transposition, hence its trace is even. (Equivalently, any odd word in S,T acts as an odd permutation in SL₂(𝔽₂).) The real spectral radius λ_k is at least λ(B)ᵏ=α^(8k): right multiplication of the nonnegative matrix Bᵏ by T increases its trace by its lower-left entry, and the expanding eigenvalue increases with trace. Let

    n_k = 1+Σ_{i=1}^k tr(A_kⁱ).

This positive integer is odd, since all powers of a transposition modulo 2 have trace zero. Cayley–Hamilton gives A_kⁱ+A_k⁻ⁱ=tr(A_kⁱ)I. Sum these identities and multiply by A_kᵏ(A_k−I) to obtain the exact matrix identity A_k^(2k+1)−I=n_k A_kᵏ(A_k−I). At this principal level there is thus an actual signed odd identity spelling of length (2k+1)(8k+1). Also n_k≥λ_kᵏ≥α^(8k²). Consequently

    σₒ(n_k)−2log_α n_k ≤ 10k+1 ≤ (10/√8)√(log_α n_k)+1.

These n_k are unbounded. The square-root scale is therefore necessary in the uniform lower bound and is realized up to constants by genuine signed principal levels.

## Consequences for registered spheres

The entire induced signed ball one layer before the first horizontal sphere is bipartite under original distance parity. At the first horizontal depth its vertex distances still lift injectively to their matching parity sheets of the canonical double cover, but both lifts of some vertex are present in the radius-(r+1) cover ball. Indeed a length-r geodesic, the first horizontal edge, and the opposite side's length-r geodesic exhibit the two lengths r and r+1 at either endpoint. More generally the two minimum parity lengths at any x sum to at least σₒ(n), by closing one path with the reverse of the other. This yields the pointwise alternate-parity delay g(x)≥σₒ(n)−2d(1,x) with the above sharp secondary correction on its lower bound. No claim about unimodality of the unsmoothed middle or tail follows just from this parity theorem.
