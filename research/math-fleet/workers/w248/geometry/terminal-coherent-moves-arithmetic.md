# Small projective sets with many coherent left moves have rational matrix representatives on a large divisor

Let Q=SL₂(Z/n)/{±I}, n≥3, with marked s,t,t⁻¹ and let F⊂Q be nonempty with f elements. For each left generator a let ν_a be the maximum size of a partial one-to-one assignment x↦z between two copies of F subject to

    z = a x b,       b ∈ {1,s,t,t⁻¹}.

In particular ν_t=ν_(t⁻¹). Suppose Σ_a ν_a ≥ (5/2+ε) f with ε>0. Put

    R=⌈log(2f)/log(1+ε/12)⌉+2,     H=2^(2R+1).

If n>24(2H)^4, at least ε f/12 distinct x∈F have the following property. For some divisor g of n, some nonzero primitive integral 2×2 matrix M, and some integer λ,

    g ≤ 6(2H)^3,        max |M_ij| ≤ 6(2H)^3,
    det M ≠ 0,          x ≡ λ M (mod n/g),        λ² det M ≡ 1 (mod n/g).

Here one chooses any determinant-one signed representative of x, and may change λ's sign. For fixed ε and f=n^o(1), the divisor loss g and size of the defining integral matrix are both n^o(1). This result applies to any subset. Its terminal application separates a matching obstruction from an arithmetic restriction. It does not assume that a mere choice of at least one image for each permitted move makes those images distinct.

## The exact 5/2 integral graph bound

Write Γ=PSL₂(ℤ) with the same projective marking. Any finite induced subgraph on B vertices in its Cayley graph has at most 5B/4 undirected edges. Use the tree of native alternating hexagons: each additional hexagon meets its parent along one rotation edge and adds the four interior vertices on a five-edge path between the endpoints of that edge. Start with the root hexagon, where every induced subgraph has at most one edge per vertex. Add a finite subtree of hexagons covering the given vertex set. If all four new vertices are present, the new portion adds at most five edges. If only k≤3 are present, their components cannot join the two old endpoints and add at most k edges. Inductively the ratio is at most 5/4. Conversely a complete tree patch of j faces has 4j+2 vertices and 5j+1 edges, so the constant is sharp in the limit.

The same bound on *directed* internal moves, 5|B|/2, holds for every finite subset of a Schreier graph of Γ with amenable stabilizer Λ. Pick representatives g_z for its vertices. Each internal marked step has a transition multiplier h∈Λ between representatives (use right multiplication and left cosets, or invert). For any prescribed small loss choose a finite Følner set E⊂Λ which is nearly invariant under all of those finitely many multipliers. Lift the finite subset by the disjoint sets E g_z in Γ. Each directed internal step lifts on a proportion arbitrarily close to one, so the integral inequality applies after dividing by |E| and taking the loss to zero. Loops and finite stabilizers require no special edge convention in this directed count.

## Label graph and a positive proportion of short nonamenable loop images

Make two copies of F. Across the copies use a maximum matching for s forward and its inverse backward. For t, put a maximum matching from either copy into the opposite copy; use their inverses for t⁻¹. Regard each matched pair for the generator and its inverse as a single undirected labeled edge (parallel edges of distinct labels are permitted). Each vertex has at most one outgoing edge for each label, and each label map is one-to-one on its domain. There are N=2f vertices, maximum degree three and average degree at least 5/2+ε. Every matched edge and its reversal have a right correction of length at most one; this follows by commuting the left and right multiplications.

Let V be a connected subgraph whose left labels on based loops generate an amenable subgroup Λ≤Γ. Map vertices to cosets of Λ by the label product of a path from the basepoint; reversing order or inverting gives the conventional right-label description. The coset is independent of the chosen path. Put w_z equal to the fiber size over coset z. The number of directed a-edges over a directed coset edge z→z' is at most min(w_z,w_z'), by the partial bijections. Summing the internal-move bounds on {z:w_z≥j} for j=1,2,… now gives at most 5|V|/2 directed edges. In particular the undirected density is at most 5/4. This argument explicitly allows many graph vertices on the same coset and possible nontrivial permutations along an integral relator.

Call a vertex good when loops within its radius-R ball have nonamenable left image. If fewer than εN/12 are good, remove them and their incident edges. The residual graph has undirected edge density at least 5/4+ε/4 since each removed vertex destroys at most three edges. Choose a nonempty induced subgraph K of greatest edge density in it. For any U⊂K, at least (5/4+ε/4)|U| edges of K are incident to U, by comparing the density after deletion of U. If a connected ball U in K has amenable loop image, at most 5|U|/4 of these edges stay inside. The next ball is therefore larger by a factor at least 1+ε/12 because each new vertex has degree at most three. If this held through radius R its population would exceed N. A ball in K has nonamenable image and hence its center was good in the original graph, contrary to deletion. Thus at least εN/12 vertices, or εf/12 physical points, are good.

## Integer matrix reconstruction

Fix a good physical point x. Use a rooted breadth-first spanning tree of its radius-R ball in the two-copy graph. Its loop-image group is generated by loops of length at most 2R+1: travel out on the tree, traverse an edge, and return on the tree. Each supplies integral determinant-one words U_i and V_i in the left and correcting right letters, both of length at most 2R+1. Choose the signed representative X of x. After the choice of a sign on V_i, the loop gives

    U_i X = X V_i   modulo n.

The left projective U_i generate a nonamenable group. All entries of U_i and V_i have absolute value at most H, by the submultiplicative maximum row-sum norm. In the four unknown coordinates of X, the stacked homogeneous linear system has coefficients bounded by 2H.

If its rational rank were four, a nonzero four-row determinant of absolute value at most 24(2H)^4 would kill all four entries of X modulo n. Because det X=1 modulo n, this would force n to divide the determinant, contrary to the hypothesis on n. Thus there is a nonzero rational intertwining matrix. Such a matrix cannot have rank one: its rational image line would be preserved by all the U_i, placing their projective subgroup inside a conjugate of the solvable triangular group. It is therefore invertible. The common rational centralizer of the U_i consists of scalars: some two matrices do not commute, and the centralizer of a nonscalar two-by-two matrix is its two-dimensional commutative polynomial algebra. Multiplying any two intertwiners by the inverse of the fixed invertible one proves the rational kernel is one-dimensional, hence the stacked rank is exactly three.

Pick three independent coefficient rows, and let W be their four signed complementary 3×3 minors. These integers are not all zero and each is bounded by 6(2H)^3. Set M=W/h entrywise in the fixed vectorization, with h the positive gcd of the four entries. The rational kernel line is spanned by M, so M is invertible over ℚ. For each pair i,j the determinant identity W_i X_j−W_j X_i≡0 mod n follows by combining the three row equations with the signed two-by-two minors in the other two columns. Set g=gcd(h,n), divide, and obtain M_i X_j−M_j X_i≡0 modulo n/g for all i,j. The primitive integer coordinates of M have a Bézout combination equal to 1. Taking the same combination of X defines λ and gives X≡λM in every coordinate modulo n/g. The determinant gives the final scalar congruence.

## Exact terminal alternative

Take F to be a nonidentity terminal sphere of the actual projective level, let P be the preceding sphere, and let N_R(F)⊂P be the right generator exterior. Write p=|P|. Let ℓ_a count x∈F having at least one eligible z∈F after a left a-step and an optional right correction. Then

    Σ_a ℓ_a ≥ 3f−2(p−|N_R(F)|).

Indeed if ax stays in F it succeeds immediately. If ax∈P and has any right F-neighbor it also succeeds. Each of the remaining right-unused lows can prevent at most two left moves: it needs a left predecessor at the still earlier rank, leaving at most two left F-neighbors. This argument uses terminal diameter at least two. It makes no claim that the accessible sets already have matchings of that cardinality.

For example, if p−|N_R(F)|≤(1/4−ε)f, then either Σ_a(ℓ_a−ν_a)≥ε f, or the arithmetic conclusion above holds with the same ε (subject to the displayed finite bound on n). In the first case at least one marked direction has a genuine partial-matching deficit at least εf/3 among its accessible vertices. The alternatives hold at every level satisfying the stated hypotheses. The exact local strip estimates in the terminal papers concern a different input and should not be replaced here by a mere comparison of f and p.

The companion matcher checks the incidence bound on every odd physical level 3 through 101. At eleven levels ≥5 the matching density exceeds 5/2. All the terminal points at these eleven levels are already **exactly** scalar multiples of either I or diag(1,−1) modulo that full level. At eleven levels the access counts and matching counts differ in at least one direction (including n=11,27,39,71,89), so the matching distinction occurs in the genuine graphs. These finite observations do not establish universal terminal descent.
