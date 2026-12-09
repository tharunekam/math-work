# Coefficient-box cycle compression and a rank-sensitive matching bound

Written proof (not a Lean or stock verdict). This extends the actual-incidence cycle method of UniversalSlopeRank.md to a prescribed low-dimensional coefficient envelope, with no carry hypothesis and no bound on the magnitudes or signs of the coefficient weights.

## 1. The theorem

Fix h>=1, B>=2 and an integer weight vector b in Z^(h+1). Consider distinct positive directions of the form d=b dot v_d, where v_d=(1,i_1,...,i_h), 0<=i_j<B. Choose one vector for each direction, and let M be the number of chosen directions (M<=B^h). Each direction has a k-term integer progression with an arbitrary independent integer start.

Let R be the rational span of the integer vectors z satisfying b dot z=0 and max_j |z_j|<=MB. Suppose dim R<=t, 0<=t<=h. There is a constant C_h depending only on h such that a sufficient length for distinct representatives is

    k >= C_h B^(h/(h+1))                 if t=0,
    k >= C_h B^t                        if t>=1.             (1)

No common spatial span is required. For dense coefficient boxes M comparable to B^h, this beats the generic cube-root length exponent in M if t=0 and h>=3, or if 1<=t<h/3. The result is structural, not a smaller unrestricted exponent.

We also give a finite form for unequal box side lengths and a scale-independent sparse fallback without the rank assumption.

## 2. Exact cycle quotient and exceptional primes

Suppose a Hall-deficient subfamily has m>=1 rows and s<m occupied integer sites A. Use a spanning forest of the multigraph on A whose consecutive row edges have vector labels v_d, oriented in the direction of increasing integer site. Integrate signed vector labels along the forest from zero in each component, obtaining F:A->Z^(h+1). For every nonforest edge (and also every forest edge), F(y)-F(x)-v_d is a signed sum of labels around its fundamental cycle. The cycle uses at most s edges, including the case of parallel edges. Every coordinate therefore has magnitude at most sB<=MB, and its dot product with b vanishes because the actual integer edge differences telescope.

Let W be the rational span of these cycle vectors, and r=dim W<=t. For a prime p, let W_p be the span of their reductions in F_p^(h+1). Its rank r_p is at most r, by the vanishing integer minors. Reducing F and taking the quotient by W_p gives a map of A into the quotient with constant increment [v_d] on every row. Its image has at most s points, independently of all starts. In particular if k>=p, each row with nonzero [v_d] supplies a full affine line.

For every d, v_d is outside W over Q since b dot v_d=d>0. Choose r independent actual cycle vectors and a nonzero (r+1)-minor of the matrix obtained by adding v_d. Call its absolute value H_d. It satisfies

    1 <= H_d <= (r+1)! (MB)^r B.

At every prime not dividing H_d, [v_d] is nonzero: the augmented matrix has rank r+1 mod p but W_p has rank at most r. When r=0, the first coordinate of v_d is 1 so every prime is good.

For fixed h and primes p>=B^(h/(h+1)), each nonzero H_d has at most J_h distinct prime factors in this range, for some constant J_h, since M<=B^h and log H_d<=O_h(log B). By Bertrand's postulate, from any integer P>=B^(h/(h+1)), P>=2, choose 2J_h+1 different primes in successive disjoint dyadic intervals (2^j P,2^(j+1)P). All are <=2^(2J_h+1)P. Averaging the bad rows over these primes yields one p at which at least m/2 row directions survive. No uniform prime avoiding every determinant is needed. If r=0, one prime in (P,2P) suffices.

## 3. Projective quotient fibres: the affine-coordinate gain

For a nonzero projective direction L in the quotient, its preimage under the linear quotient map is a subspace of dimension r_p+1. If it contains a coefficient vector with first coordinate 1, its intersection with that hyperplane is an affine space of dimension r_p. Projection onto a suitable r_p of the last h coordinates is injective on this affine space: choose a nonzero maximal minor of a basis matrix of its translation space.

Consequently the number of integer box vectors mapping to any such projective class is bounded by

    mu_r(p)=B^r ceil(B/p)^(h-r).                          (2)

Indeed choose the integer values of the pivot coordinates first (B choices each); the remaining residues are determined and each has at most ceil(B/p) lifts. Since r_p<=r<=t and B>=ceil(B/p), the right side with t in place of r is valid as well. This is a bound on actual integer-vector multiplicity, not just residues. It remains true when W_p is not contained in the hyperplane of first coordinate zero.

For an unequal box with side lengths B_j, the same reasoning gives the sharper bound

    mu_t(p)= max_{J subset [h], |J|<=t}
               product_{j in J} B_j * product_{j not in J} ceil(B_j/p).

One can use the actual quotient rank or this envelope bound. This replaces any carry or positional separation hypothesis.

## 4. Elementary directional counting in the quotient

In F_p^a, a set containing full affine lines in N distinct projective directions has at least c_h p N sites for 1<=a<=h+1, with c_h=1/(2^(h+3)(h+1)!) sufficient. For a=1 this is immediate. For a>=2, choose a linear functional nonzero on at least N/2 directions by averaging (each direction is killed with probability 1/p). Normalize those directions to (u,1) by choosing coordinates. Write N' for their number. Take T=ceil(p^(a-1)/N') independently uniformly sheared copies of the set by (x,z)->(x+wz,z). Expected coverage is at least (1-e^-1)p^(a-1)>p^(a-1)/2; thus some copies cover more than half the normalized directions. Their union has at most T times the original size.

A nonzero polynomial of total degree D=floor((p-1)/2) vanishing on that union would vanish identically on each full line (degree<p). Its nonzero leading homogeneous part dehomogenizes to a nonzero polynomial of degree <=D in a-1 variables. The elementary grid root bound gives at most D p^(a-2)<p^(a-1)/2 zeros, a contradiction. Dimension counting therefore gives union size >=binom(D+a,a)>= (p/2)^a/a!. Since T<=2p^(a-1)/N', dividing proves the stated c_h bound. This is the usual elementary polynomial argument, included to state precisely the input; no historical novelty is claimed for it.

For the prime chosen in Section 2, at least m/2 surviving rows yield at least m/(2 mu_t(p)) distinct projective directions, by (2). Thus

    s >= c_h p m/(2 mu_t(p)).                              (3)

This is also a finite sufficient criterion whenever the actual cycle rank and a good prime are known: k>=p and c_h p >=2 mu_t(p) rule out deficiency if at least half the rows survive. It applies to every independently placed family.

## 5. Choosing length and consequences

Take P=ceil(D_h B^(h/(h+1))) if t=0. For p>P, if p<=B, then mu_0(p)<= (2B/p)^h, hence p/mu_0(p)>=D_h^(h+1)/2^h. If p>B, mu_0(p)=1. For t>=1 take P=ceil(D_h B^t), so p>B, mu_t(p)=B^t, and p/mu_t(p)>D_h. Choose D_h sufficiently large that (3) gives s>=m in all cases. Taking k at least the largest prime bound in Section 2 proves (1), with all constants depending only on h. If k>=M then Hall is immediate, so vacuous large thresholds cause no difficulty.

For a concrete rank-zero family choose b_j=T^j, 0<=j<=h, with integer T>2MB+1, and all M=B^h vectors. Every nonzero coefficient vector of sup norm <=MB has a largest nonzero index j whose contribution to the dot product dominates the sum of smaller-index contributions. Thus R=0, all directions are positive and distinct, and (1) gives k=O_h(M^(1/(h+1))). For h>=3 this improves the generic cube-root length bound as a function of the family cardinality. These directions can be extremely sparse in the ambient interval; this example is not an unrestricted exponent saving.

Rank-t cases need not have a separated positional representation. The condition involves the dimension of all short relations, not the magnitudes of the weights. For a concrete rank-one full box take h>=4, M=B^h, T>4MB+1, b_j=T^j for 0<=j<h and b_h=T^(h-1)+1. A short relation z rewrites as a base-T combination with coefficients z_0+z_h, z_1,...,z_(h-2), z_(h-1)+z_h of magnitudes <=2MB. Largest-index domination shows all these coefficients vanish. Conversely (-1,0,...,0,-1,1) is a short relation, so R has dimension exactly one. Two box vectors cannot give equal directions: their difference would be a short relation with first coordinate zero, forcing z_h=0 and then every coordinate zero. The full family therefore has M distinct positive directions and k=O_h(B)=O_h(M^(1/h)), strictly better than the cube-root length for h>=4. The bound transfers to cyclic progressions whenever the exact empty-gap lifting lemma of FiniteModulus.md applies, without requiring the cyclic modulus to be prime.

## 6. Arbitrary rank: compress the actual witness to bounded integer directions

There is also a useful scale-independent fallback. Keep the actual deficient subfamily and W from Section 2. Choose independent cycle vectors and pivot columns of their matrix. By Cramer's rule, the integer nullspace of that matrix contains a rational basis of integer vectors whose coordinates are bounded by

    H = (h+1)! (MB)^h

(use determinant-scaled free variables, with the standard basis when r=0). The real direction weights b belong to this nullspace. Thus each of the m forms v_d and each of the m(m-1) forms v_d+v_e and v_d-v_e (unordered pairs) restricts to a nonzero linear form on it. Choose an integer combination of the basis vectors with coefficients in {0,...,m^2}. Each of these m^2 forbidden forms vanishes on at most (m^2+1)^(a-1) coefficient tuples, where a=h+1-r>=1, by solving in a coordinate with nonzero coefficient. The union is strictly smaller than the full grid. Hence some integer b' has all b' dot v_d nonzero and pairwise distinct in absolute value, and max |b'_j|<=(h+1)m^2 H.

The scalar map x -> b' dot F(x) realizes every row as a genuine integer progression with signed difference b' dot v_d. Reverse negatively oriented rows. The new occupied union has at most s sites and has the same number of distinct positive directions, bounded by

    n' <= (h+1)^2 B m^2 H.

This construction allows collisions of different original sites; such collisions only strengthen Hall deficiency. It does not need to preserve nonincidences. Because M<=B^h, n'<=B^O_h(1), regardless of the original weights. Applying the written arbitrary-start sparse estimate of ../unrestricted-upper/SparsePeriodSets.md to this compressed witness, uniformly over all m<=M, yields a sufficient common length

    O_h(M^(1/3) exp(O_h(log(2B)/log log(3B)))).

For fixed h and B polynomially bounded in M this is M^(1/3+o(1)), independent of the ambient size or starts. This fallback depends on the earlier written sparse estimate and is not a formal verification of that estimate.

## 7. Scope

The new argument is the bounded-coefficient cycle quotient, the affine projective fibre bound, exceptional-prime averaging, and integer compression of actual Hall witnesses. The fixed-dimension polynomial lemma and prior sparse bound are dependencies. No claim of an improvement on the unrestricted all-divisor endpoint, the prime-only worst case, the registered modular child, or the prize root is made. A generic dense interval of directions need not have low short-relation rank; for h=1 the rank-zero bound is not an improvement on the affine-envelope cube-root theorem. No Lean or stock verdict on this manuscript.
