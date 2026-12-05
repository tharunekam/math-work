# Directional profiles of square-free cube graphs

Let H be any square-free spanning subgraph of the n-cube, n≥1. Put V=2^(n−1), the number of vertices of each parity. On the even vertices define F[x,i] to be the indicator that the edge in direction i at x belongs to H. Since each cube edge has one even endpoint, the density of ones in F is the edge density ρ of H. All the results also hold with the parity classes interchanged.

## The local rank bound

At an odd vertex v, fix any subset J of its retained directions. For i,j∈J define M[i,j]=F[v⊕e_i,j]. The diagonal entries equal one. For distinct i,j the product M[i,j]M[j,i] vanishes, because otherwise the square with corners v, v⊕e_i, v⊕e_j and v⊕e_i⊕e_j would be full. Thus M is a fooling-set matrix.

Let s be the real rank of M. Factor M[i,j]=a_iᵀ b_j with a_i,b_j∈ℝ^s. For X_i=b_i a_iᵀ one has tr(X_i X_j)=M[i,j]M[j,i]=δ_ij. Consequently the X_i are linearly independent, and tr(X²)>0 for every nonzero X in their span. The projection X↦(X+Xᵀ)/2 is injective there. Indeed any nonzero element of its kernel is real skew-symmetric and satisfies tr(X²)=−Σ_ij X[i,j]²<0. As the target space of symmetric s×s matrices has dimension s(s+1)/2, this proves

    |J| ≤ s(s+1)/2.

In particular, for any set C of directions, taking J to be the retained directions at v in C bounds d_C(v) by r_C(r_C+1)/2, where r_C is the real rank of the profile restricted to the columns C. For a partition into direction sets, these bounds may be added. Over an arbitrary field the identity M⊙Mᵀ=I yields the usual s² upper bound on |J|, since a Schur product of two rank-s matrices has rank at most s².

There is also an exact rectangle bound. A rectangle U×C entirely made of ones in F cannot contain two of the diagonal entries of M. Otherwise it would contain both cross-entries. Every cover of the ones of F by such rectangles therefore has size at least max_v d(v). More generally, in each rectangle U×C, at most one edge incident to a given odd vertex can be represented.

The linear-algebra argument belongs to the literature on fooling sets. For terminology and the field-independent bound, see Mirjam Friesen, Aya Hamed, Troy Lee and Dirk Oliver Theis, *Fooling-sets and rank*, arXiv:1208.2920. This note uses a direct proof of the real bound and identifies the relevant local submatrix of the cube direction profile.

## Direction blocks with approximate agreement

Partition the n directions into k nonempty blocks. For a block C of size m write d_C(x) for its retained degree at x and p_C for the density of its edges. Define

    ε_C = (1/(Vm)) Σ_{even x} min(d_C(x), m−d_C(x)).

This is the smallest bit-error fraction on this block when at each even site one bit predicts all its m directional incidences. Let ε=Σ_C (m/n)ε_C.

Count the pairs of distinct retained edges centered at odd v and using directions in C. Each such pair, with directions i,j, has at least one missing cross-edge. Charge it to one such failure, using a fixed tie breaker. If the failure is at x=v⊕e_i, record (x,i,j), where the i-edge is retained and the j-edge is missing. This record reconstructs v and its pair, so the charge is injective. Thus

    Σ_{odd v} d_C(v)(d_C(v)−1)/2 ≤ Σ_{even x} d_C(x)(m−d_C(x)).

The odd mean degree in C is m p_C. By convexity and by bounding the product at x by m min(d_C(x),m−d_C(x)), this gives

    p_C²−p_C/m ≤ 2 ε_C.

In particular p_C≤1/m+√(2ε_C). When p_C≥1/m this follows by bounding (p_C−1/m)² by p_C(p_C−1/m), and otherwise the estimate is automatic. Weighted Cauchy–Schwarz then gives

    ρ ≤ k/n + √(2ε).

As a consequence a profile with k=o(n) blocks and ε=o(1) has edge density tending to zero. For exact agreement one has the stronger pointwise d_C(v)≤1 at every odd vertex by the square obstruction.

## Approximate transposition invariance

For distinct i,j let τ_ij exchange coordinates i and j, optionally conjugated by a translation of the cube. It fixes every {i,j}-face setwise, interchanging the four edges in two pairs. Let Δ_ij be the number of edges in directions i,j in the symmetric difference H△τ_ij H. On each face write h for the number of retained edges and D for its contribution to Δ_ij. If h≤2 then h≤2+D/2. If h=3 then D=2. Square-freeness excludes h=4. Summing the inequality over the 2^(n−2) faces for this pair gives

    e_i+e_j ≤ 2^(n−1) + Δ_ij/2.

Here e_i counts H's edges in direction i. If λ_ij≥0 is any fractional perfect matching on the directions (the incident weights at each direction sum to one), then

    e(H) ≤ n·2^(n−2) + ½ Σ_{i<j} λ_ij Δ_ij.

If H is invariant under independent permutations within disjoint coordinate blocks each of size ≥2, assign weight 1/(m−1) to each pair within a block of size m. This yields ρ≤1/2 for every such H. This symmetry condition differs from equality of membership bits across columns at the same even site. It permits those bits to vary with the corresponding coordinate values.

The rank, profile-error and transposition estimates give conditional upper bounds and unconditional structural constraints. None proves the universal asymptotic half-density conjecture.

## Size of the mismatch budget on odd-face signings

Even a sharp known subclass can have a large mismatch count for every coordinate pairing. Suppose every coordinate face has an odd number of retained edges. Each such face then has one or three retained edges. In either case, the two reflection orbits of edges contain exactly one orbit with unequal bits. Equivalently exactly one of the two vertices fixed by the coordinate transposition has different incidence bits in its two directions. This gives exactly 2^(n−2) mismatches for every pair of directions, even after conjugating the swap by a cube translation. It follows that a proof based on vanishing unsigned mismatch counts would exclude this subclass.

Such signings exist in every dimension. In coordinates numbered from 1, assign the sign (−1)^(x₁+⋯+xᵢ₋₁) to the edge in direction i at x, retaining the positive signs. Along a square on i<j, the i-sign is unchanged by toggling j, and the j-sign changes under toggling i. Hence every face has sign product −1. Direction 1 is entirely present and every higher direction is present exactly half the time, so density is (n+1)/(2n). A single fixed positive density excess would require distinguishing the contribution of three-edge faces from that of one-edge faces.
