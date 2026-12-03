# Polynomial pair sums in a low-dimensional affine space

For distinct rational functions over Q, clear one common denominator and remove the common polynomial gcd. This gives a primitive tuple of polynomials F_i in Q[T] defined up to a common nonzero rational factor. Count distinct monic nonconstant Q[T]-irreducibles dividing restricted pair sums. Assume the tuple can be simultaneously made strictly positive at one real specialization, by a common sign choice if needed. In particular no restricted sum vanishes identically. A tuple is projectively constant if all its entries are rational multiples of one function. Such tuples can encode arbitrary integer instances entirely in scalar factors.

## Linear dimension two

A primitive tuple spanning a two-dimensional Q-space has at least n−2 supporting irreducibles. Take a polynomial basis U,V. It is coprime because the tuple is primitive. On its real coefficient plane take the first coordinate to be evaluation at a common positive specialization and take an independent second coordinate. The first coordinates are positive, so all vertex directions have finite slopes. At least two different slopes occur. Order distinct slopes τ₁<⋯<τₛ with multiplicities m_j. Between adjacent slopes τ_j,τ_{j+1}, the direction of a pairwise sum is strictly monotone in the ratio of the two positive first coordinates. Across these two groups there are at least m_j+m_{j+1}−1 ratios by taking logarithms and ordering the two real sets. The resulting open slope intervals are disjoint. Their counts sum to at least n−1 because every interior multiplicity is at least one. Two nonproportional coefficient directions give coprime polynomials since a common irreducible would divide both U,V. At most one direction is a constant polynomial. The claim follows.

If m vertices are proportional multiples of some nonzero H while another vertex K is not proportional to H, their m incident edges to K also give at least m−1 irreducibles. Strip gcd(H,K) and observe that K+cH for the m distinct rational c give distinct coprime pencil directions.

## Affine dimension two with arbitrary polynomial degrees

There is an absolute c>0 such that every non-projectively-constant tuple of n≥4 positive-at-one-point vertices of affine Q-dimension at most two has at least cn supporting irreducibles, for all sufficiently large n. Affine dimension one is covered by the linear dimension two proposition. The polynomial degrees, generator sizes and tuple within the plane are unrestricted.

Suppose the affine hull is genuinely a plane. Write

    F_i = F_0 + b_i U + c_i V,       P={(b_i,c_i):1≤i≤n} ⊂ Q²,

where U,V are linearly independent and P is not collinear. Let D=max(deg F_0,deg U,deg V)≥1. Primitivity implies gcd(F_0,U,V)=1. For a sum-coordinate s=(s₁,s₂), put W(s)=2F_0+s₁U+s₂V. Let k be the number of supporting irreducibles and L the maximal number of collinear points of P.

A real line containing L coefficient points gives L operands in a pencil over Q, as any two rational points on the line span its affine hull over Q. If its polynomial subfamily is not projectively constant, its primitive reduction has at least L−2 factors and the full pair sums retain those factors. Otherwise the full family supplies an outside operand not proportional to the common subfamily, giving at least L−1 factors by the anchored pencil argument. Consequently k≥L−2.

Suppose for contradiction there is a sequence n→∞ with k=o(n). Then L=o(n). Every edge W(s) has degree D except when s belongs to the single affine line where its leading coefficient vanishes, or an empty set if the leading coefficient is constant nonzero. The leading coefficient cannot vanish identically by definition of D. On any fixed affine line, at most nL/2 unordered pair sums land there: for each first endpoint the second is on a translate of the same line. Thus

    ∑_{i<j} deg(F_i+F_j) ≥ D (binom(n,2)−nL/2) = (1/2−o(1))Dn².

For every supporting irreducible G and exponent j≥1 form the locus of rational s with Gʲ dividing W(s). This is a nested sequence of affine Q-subspaces (linear equations over Q). Each is empty, a line, or a point. The full plane is impossible by primitivity. Count only layers attained by at least one edge. Point layers for a given G all consist of the same point. A fixed sum vector represents at most n/2 unordered edges. Each attained exponent has j·deg G≤D. Summed over all G, point layers contribute at most knD/2 to the degree sum.

Line layers for a fixed G are nested, hence they coincide if they occur. There are thus at most k distinct line directions, comprising a set H. For each fixed v∈H choose a nonzero rational vector (v₁,v₂) along v. A line of direction v at layer (G,j) forces Gʲ∣v₁U+v₂V. This latter polynomial is nonzero and of degree at most D. Therefore, for every fixed direction v, the sum of weights deg G of all its line layers is at most D, including multiplicities j.

For direction v let R_v be the number of unordered pairs in P whose difference has direction v. If a line of direction v is prescribed as the target of a sum, choose a linear functional ℓ with kernel v and write N_t for the number of points with ℓ=t. For any offset a the ordered additive count is ∑_t N_t N_{a−t}≤∑_t N_t²=n+2R_v by Cauchy. Unordered off-diagonal pairs count at most half this. All line layers together contribute at most

    D(kn/2 + ∑_{v∈H} R_v).

It remains to show ∑_{v∈H}R_v=o(n²). For any fixed integer B≥2, lines containing fewer than B points contribute at most Bn|H|/2=o(n²) in total, since lines of one direction partition P. The Szemerédi–Trotter incidence theorem bounds the number of t-rich lines by O(n²/t³+n/t), uniformly for t≥2. Dyadic summation from B up through L bounds the total number of pairs on all these rich lines by O(n²/B+nL). Indeed each dyadic block with occupancy [t,2t) contributes O(n²/t+nt). Let n→∞, then B→∞. This proves the desired o(n²). The resulting aggregate upper bound o(Dn²) contradicts the degree lower bound. The sequential contradiction supplies an absolute positive lower constant for all sufficiently large n.

The weighted-direction estimate is what permits arbitrary polynomial degrees. A factor's degree counts at every relevant valuation layer and cannot be freely repeated across parallel lines. In higher affine dimension a positive-dimensional layer can have many line directions, so the same argument does not directly apply there. The proof gives a linear lower bound, not the sharp n−2 suggested by pencils.

Primary incidence source: E. Szemerédi and W. T. Trotter Jr., *Extremal problems in discrete geometry*, Combinatorica 3 (1983), 381–392. [Author's PDF](https://trotter.math.gatech.edu/papers/38.pdf).

## Fixed-family integral specialization

Let k be the number of distinct nonconstant irreducibles supporting a fixed primitive tuple of polynomials. After scaling by a fixed rational constant, use integer coefficients. For all but finitely many integer parameters t, the specialized, commonly gcd-reduced restricted sums have at least k−1 distinct rational prime factors. If every supporting irreducible has degree at least two, the bound is k. This assertion also counts primes of absolute values when the specialized vertices or their sums are negative; the positive-specialization instances relevant to Erdős can of course be considered separately.

Choose primitive representatives G₁,…,G_k∈Z[T]. Put in a fixed finite set S all primes dividing pairwise nonzero resultants, all nonzero contents involved in the finite collection of pair factorizations, and all primes dividing a fixed nonzero Bézout integer for the primitive integer-coefficient tuple F_i. The latter exists by clearing denominators from a Q[T] gcd identity. Common specialized integer gcd can therefore involve only S. Distinct G_i(t) can share a prime only in S. Exclude the finitely many parameters where a nonzero vertex difference or restricted sum vanishes.

For a fixed irreducible G with at least two roots α,β, let K be a splitting field. Enlarge the allowed finite set of places of K by all archimedean places, the places above S, and the primes in the leading coefficient, denominators of roots and α−β. If G(t) has only prime divisors in S, the factors t−α,t−β are units outside these enlarged places: all roots are integral locally and the product with leading coefficient is a unit. Hence (t−α)/(β−α) and −(t−β)/(β−α) are units with sum one. The two-variable S-unit equation has finitely many solutions, and the first term determines t. For two distinct linear G_i,G_j, the same proof over Q, using their distinct rational roots and enlarging S for coefficients, shows that both can be S-smooth simultaneously at only finitely many t. There are finitely many individual nonlinear factors and pairs of linear factors. Excluding their exceptional parameters leaves at most one specialized factor without a private prime outside S. Its privates survive common gcd normalization and divide the relevant positive or absolute restricted sums.

This is qualitatively sharp even for a single linear factor, whose value can be a power of a fixed prime infinitely often. The finite exceptional set depends on the entire polynomial tuple. It cannot be discarded uniformly along a sequence of deliberately tuned families. Degree-zero integer contents may contribute further primes and have no function-field irreducible cost.

A primary general S-unit finiteness reference is J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. of Math. 155 (2002), Theorem 1.1. [Publisher](https://annals.math.princeton.edu/2002/155-3/p04).
