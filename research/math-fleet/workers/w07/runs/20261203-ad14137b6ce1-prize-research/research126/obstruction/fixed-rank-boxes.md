# A prime-support lower bound for bounded-doubling sets

**Theorem.** Fix a positive integer d and a real C≥1. There exist c_{d,C}>0 and N_{d,C} such that for every set A of n≥N_{d,C} distinct positive integers contained in a generalized arithmetic progression

    {T + c₁x₁ + … + c_d x_d : x∈Z^d, 0≤x_i<L_i},

with integer coefficients, positive integral L_i and volume V=∏_i L_i≤Cn, its restricted pair sums have at least c_{d,C} n/log n different prime divisors. Properness of the parametrization is unnecessary.

**Corollary.** For each fixed K₀≥1, the same lower bound with a K₀-dependent positive constant holds whenever |A+A|≤K₀|A|. Indeed the integer Freiman theorem gives an enclosing proper generalized arithmetic progression of rank and volume ratio bounded in terms of K₀. See B. Green and I. Z. Ruzsa, *Freiman's theorem in an arbitrary abelian group*, J. Lond. Math. Soc. 75 (2007), 163–175, DOI https://doi.org/10.1112/jlms/jdl021 and author preprint https://arxiv.org/abs/math/0505198. Thus every sequence of little-o witnesses would have |A+A|/|A| tending to infinity. The same conclusion holds for sets of nonnegative integers after discarding zero.

This is an informal mathematical result for one class of sets. A derivation follows. It depends on the primitive-height inequality established separately in `../construction/NONLINEAR.md` and independently checked in `height-audit.md`. It is not a proof of the open root.

## Proof

If the theorem fails, with d,C fixed there is a sequence A of increasing sizes n and k=o(n/log n) different supporting primes. First discard dimensions with a short side. Passing to a subsequence, each L_i either tends to infinity or stays bounded. Fix the bounded-side coordinates on a largest slice, taking one chosen representative for each original element of A. There are at most a fixed number B of slices. The selected slice has n'≥n/B distinct elements, has at most k=o(n'/log n') supporting primes, and lies in a box on the remaining coordinates of volume at most C B n'. Its offset absorbs the fixed coordinates. At least one coordinate remains since n tends to infinity. Relabel the dimension, density constant and cardinality. It suffices to derive a contradiction with every L_i tending to infinity and n≤V≤Cn.

Choose one integer grid point representing each element of A. Write a_* for the largest member of A and put

    h = gcd(a_*+T,c₁,…,c_d),   F(x) = (a_*+T+Σ_i c_ix_i)/h = u+b·x,
    H = 2a_*/h.

The gcd is positive since at least two different values are represented, hence at least one coefficient is nonzero. The coefficients u,b₁,…,b_d have gcd 1. Substituting the cell of a_* shows h|2a_*. Similarly h divides 2T because a_*−T is an integral linear combination of the c_i. Thus h divides 2a for every a∈A, so h/gcd(h,2) divides all A. Every gcd-reduced restricted pair sum is at most 2H.

Let B consist of the n−1 chosen cells representing elements different from a_*. Then F(x) for x∈B are distinct positive integers in [H/2,H], and every prime dividing one of them is a supporting prime of A. Set

    B_{p,j}={x∈B:p^j|F(x)},   m_{p,j}=|B_{p,j}|.

Only primes for which B_{p,1} is nonempty are used below. For each such prime p, some b_i is nonzero modulo p. Otherwise p|u by F(x)≡0 at an active cell, contradicting primitiveness. Consequently the homomorphism x↦b·x mod p^j from Z^d onto Z/p^j is surjective. Differences of points in B_{p,j} lie in its kernel, a sublattice of index p^j. The exact valuation identity is

    (n−1) log(H/2) ≤ log(∏_{x∈B}F(x)) = Σ_{p,j} m_{p,j} log p.            (1)

### Full-dimensional levels

If the affine span of B_{p,j} is d-dimensional, triangulate its convex hull using every point of B_{p,j} as a vertex. Such a triangulation is obtained by successively inserting input points into a triangulation, subdividing incident faces when a new point lies on a face. Every vertex is incident to some d-simplex, so the number of vertices is at most (d+1) times the number of d-simplices. Every nondegenerate simplex in this triangulation has volume at least p^j/d!, because the determinant of d independent difference vectors is a nonzero multiple of the lattice index p^j. The total hull volume is at most V. Thus p^j≤d! V and m_{p,j}≤(d+1)!V/p^j. It follows that all full-dimensional levels together contribute at most

    O_d(V) Σ_{p^j≤d!V} log p / p^j = O_d(V log(2V)).                        (2)

For the last estimate, the j=1 part follows from θ(x)=O(x) and partial summation, and the j≥2 part is bounded by convergence of Σ_p log p/[p(p−1)].

### Lower-dimensional levels

Fix 0<ε<1, to be chosen solely in terms of d,C. In the rescaled coordinates y_i=x_i/L_i the box is contained in the unit cube. Any finite collection of points in [0,1]^d whose affine span has dimension t≤d−1 is covered by at most C_d ε^{−t} subsets of Euclidean diameter at most ε. To verify this, select a maximal family of its points separated by more than ε/2 in Euclidean distance. Disjoint balls of radius ε/4 around their centers inside the affine t-plane fit in a ball of radius √d+ε/4 around one chosen center. Comparing t-dimensional volumes bounds the size by (1+4√d/ε)^t. Maximality gives a cover by balls of radius ε/2. At t=0 one set suffices. Enlarge C_d to make this bound ≤C_d ε^{−(d−1)} for all permitted t.

Let W be the fixed set of integer vectors w satisfying |w_i|≤εL_i for each i and 0<|b·w|≤H. For a nonempty lower-dimensional B_{p,j}, a largest patch in the cover above contains at least m_{p,j} ε^{d−1}/C_d of its points. Fix one point in this patch. Subtracting it from the others gives distinct nonzero vectors w∈W for which p^j|b·w. The bounds defining W hold because the coordinates lie in the same diameter-ε patch and the F-values are distinct and lie in [H/2,H]. This gives

    m_{p,j} ≤ C_d ε^{−(d−1)} (1+ Σ_{w∈W} 1_{p^j | b·w}).                    (3)

For each participating p, the nonempty depths have j≤(log H)/(log p). Therefore the '1' term in (3), summed over the lower-dimensional nonempty levels with weight log p, costs at most k log H before the prefactor. For each w∈W,

    Σ_{p,j:p^j | b·w} log p = log |b·w| ≤ log H.

Consequently all lower-dimensional levels together contribute at most

    C_d ε^{−(d−1)} (k+|W|) log H.                                         (4)

Eventually εL_i≥1 for every i. Thus |W|≤∏_i(1+2εL_i)≤3^d ε^d V. Choose ε so small that C_d 3^d ε C≤1/8. For this fixed ε the term C_d ε^{−(d−1)}k is ≤n/8 for all sufficiently large n. Accordingly (4) is at most (n/4)log H. Combining this with (1),(2) and V≤Cn gives log H=O_{d,C}(log n). The primitive-height inequality now contradicts k=o(n/log n), since every primitive pair sum is at most 2H. This proves the theorem and the corollary.

## Energy consequence

Define E(A)=|{(a,b,c,d)∈A⁴:a+b=c+d}|. A sequence with k=o(n/log n) also satisfies E(A)=o(n³). Otherwise there is a subsequence with E(A)≥η n³ for some fixed η>0. The Balog–Szemerédi–Gowers theorem supplies subsets B⊂A with |B|≥c(η)n and |B+B|≤C(η)|B|. Applying the bounded-doubling corollary to B contradicts P(B)⊆P(A) and k=o(n/log n). An independently formalized statement of the additive-combinatorial input is available in the Archive of Formal Proofs at https://isa-afp.org/entries/Balog_Szemeredi_Gowers.html . This is an external theorem application, not a formalization of the present lower bound.
