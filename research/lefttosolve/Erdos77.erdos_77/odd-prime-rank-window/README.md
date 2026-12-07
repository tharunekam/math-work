# A rank gap above k in every odd characteristic at maximum Ramsey order

Let G avoid both a clique and an independent set of size k and have maximum possible order N=R(k,k)−1. For a characteristic p write r_p for the least rank of a matrix over any field of that characteristic with the ordinary adjacency entries off its diagonal and an arbitrary diagonal. The minimum exists because rank is an integer. As k tends to infinity,

    min over odd primes p of r_p ≥ k + (2−o(1)) k/log₂ k.

Characteristic zero already requires Ω(k²). The conclusion leaves characteristic two separate. For fixed C>0 there are at most floor(C/2) odd primes p with r_p≤k+C k/log₂k for all sufficiently large k. In particular, if C<2 there are none, and if 2≤C<4 there is at most one. These bounds are uniform over the choice of maximum-order graph. They concern matrix fits for that graph. They do not evaluate the diagonal Ramsey limit.

## A large clique on a Boolean diagonal

It suffices to work with a fitting matrix M of rank r≤2k. The diagonal matrix with entries M_ii²−M_ii equals the difference of the entrywise square and M itself, since each off-diagonal entry is zero or one. An outer-product factorization of M shows its entrywise square has rank at most r². Thus at most e≤r²+r vertices have non-Boolean diagonal. Delete them. The remaining matrix has entries in the prime field, and its rank there equals its rank over the coefficient field by the minor criterion.

Write A,B for its zero- and one-diagonal sets. Let a be the red clique number on A, b the blue clique number on B, where red is adjacency. Joining each vertex of a (k−a,k−b)-avoider to every member of A and to no member of B still avoids both colors of size k. Every red clique using a new vertex can use at most a old vertices, and every blue such clique can use at most b. Taking an auxiliary graph of maximum order gives R(k−a,k−b)≤e+1. This is the generic near-critical gluing inequality in [research PR 494](https://github.com/tharunekam/math-work/pull/494).

For all large k, take t=ceil(6 log₂ k). Erdős's first-moment bound gives R(t,t)>4k²+2k+1≥e+1. Monotonicity then implies max(a,b)>k−t. In the second case complement the graph and replace M by J−M on the surviving vertices. Its rank increases by at most one, and B becomes the zero-diagonal set. There is a zero-diagonal clique of order h≥k−t−1 such that p does not divide h−1: take the clique just obtained, omitting one vertex if necessary. Always h<k. We use the ordinary prime-field matrix on all of the surviving vertices, including both types of diagonal.

## Residual space and the distance constraint

The clique block P=J−I has inverse −I+J/(h−1). For each vertex v outside it let x_v∈{0,1}^h be its adjacency trace. Eliminating P by simultaneous row and column operations gives a symmetric residual matrix S of rank d≤r+1−h, with

    M_uv = −x_u·x_v + |x_u||x_v|/(h−1) + S_uv.

The entries in this identity are in F_p. Write S_uv=B(z_u,z_v) for a nondegenerate symmetric bilinear form of dimension d. One construction is to quotient the coordinate space of the symmetric matrix S by its radical; the classes of the coordinate vectors provide z_u.

Since p is odd, the space contains a totally isotropic subspace L of dimension at least (d−2)/2. For completeness diagonalize the form. In dimension at least three take three nonzero diagonal coefficients a,b,c. The sets a·{quadratic residues including 0} and −c−b·{quadratic residues including 0} each have (p+1)/2 elements, so there is an isotropic vector (x,y,1). A vector pairing to 1 with it can have its norm made zero by subtracting the appropriate multiple of the first vector, since 2 is invertible. Split off the resulting hyperbolic plane and continue. Its first vector in each plane spans the required L along with those from the other planes.

Partition the surviving exterior vertices by (i) coset z_v+L, (ii) integer weight w=|x_v|, and (iii) diagonal α=M_vv∈{0,1}. There are at most 2(h+1)p^((d+2)/2) such parts. Within a part the diagonal reconstruction formula fixes B(z_v,z_v). Since differences lie in L and 2 is invertible, B(z_u,z_v) has that same value for every pair. Subtracting the diagonal reconstruction from the off-diagonal one gives, for distinct u,v in that part,

    δ(x_u,x_v)=w−|x_u∩x_v| ≡ M_uv−α ∈ {−α,1−α} mod p.

Here δ is the integer half-Hamming distance for two equal-weight binary strings. A repeated trace has δ=0 and therefore M_uv=α, so its multiplicity is at most k−1.

For a part's distinct traces, every positive distance is at most floor(h/2), and there are at most D=min(h, floor(h/p)+2) admissible positive distances. For each trace x, the real polynomial product of w−sum_{i∈x} y_i−j over those allowed positive integers j vanishes on all other distinct traces and is nonzero at x. On the Boolean cube the products may be multilinearized without changing evaluations. The independent evaluation functions therefore bound the number of distinct traces by V(h,D)=sum_{j=0}^D binom(h,j). This is the ordinary few-distance polynomial argument, in the tradition of Frankl and Wilson. The resulting finite inequality is

    N ≤ e+h + 2(k−1)(h+1) p^((d+2)/2) V(h,D).

## Using the joint determinant constraint

Suppose r≤k+C k/log₂ k. The fixed-prime theorem in [PR 498](https://github.com/tharunekam/math-work/pull/498), applying published approximate duality to hereditary homogeneous pairs, gives r=Ω_p(k log k) for each fixed odd prime. Thus the smallest odd prime that can occur in this rank range tends to infinity. Uniformly over these primes, D/h≤1/p+O(1/h)=o(1), hence log₂ V(h,D)=o(k) by the binary entropy bound (or V≤(D+1)(eh/D)^D when D≤h/2). Also N≥2^(k/2−o(k)) by Erdős's first moment, while e+h is polynomial. Consequently

    (r−k+O(log k)) log₂ p ≥ (1−o(1)) k.                 (1)

The O(log k) absorbs k−h and absolute constants. All small-o terms are uniform in the maximum-order graph and the qualifying primes.

The determinant result in [PR 501](https://github.com/tharunekam/math-work/pull/501) supplies a nonsingular disjoint Boolean minor of real rank Ω(k²) in each such graph. A *single* s-minor, chosen with s=floor(u ln u) and u=floor(k+C k/log₂ k), bounds the product of all eligible primes via Wilson's determinant divisibility and the Boolean Hadamard bound. Specifically that product is at most (sqrt(e)/2+o(1))sqrt(u ln u). Thus the sum of their base-two logarithms is at most (1/2+o(1))log₂ k. If C is positive, (1) gives each such logarithm at least (1/C−o(1))log₂ k. There can be at most floor(C/2) eligible odd primes for large k; discreteness handles equality C/2∈ℕ. The same argument with each fixed C<2 proves the advertised 2−o(1) gap. If an eligible matrix was originally defined over an extension field, both the deletion argument and the disjoint determinant apply unchanged.

This conclusion uses nontrivial published inputs through PRs 498 and 501. Its new part is the near-saturated clique extraction after polynomially many diagonal deletions and the constant-pairing partition of the residual space. The analytic conclusion is a paper proof.

## Simultaneous rank excess and an additive order gap

There is a joint inequality for fixed A>1. For a single critical graph let E comprise all odd primes with r_p≤Ak. The denominator in (1) may be taken separately for each p. The first gap result already gives r_p−k≥(2−o(1))k/log₂k, so O(log k) is negligible compared with each excess. Apply the common determinant bound with u=floor(Ak), and sum (1) after division by these positive excesses. The result is

    sum over p in E of k/(r_p−k) ≤ (1/2+o(1)) log₂ k.

For the j-th smallest rank over distinct odd primes and each fixed j≥1 there is a second-order refinement. Write L=log₂k. That rank is at least

    k + 2j k / [L+log₂L+log₂(e·ln 2/4)+o(1)].

Only the case where j eligible ranks fall below k+3j k/L needs proof. The first-order argument shows all j primes are at least k^(1/(4j)) for large k. Uniformly over them, the trace volume contributes O_j(k^(1−1/(4j))log k)=o(k/L²) to its base-two logarithm. The other polynomial factors likewise contribute o(k/L²). Thus each satisfies (r_p−k+O(L)) log₂p ≥ k−o(k/L²), using the first moment in the form N≥2^(k/2−O(log k)). For u=floor(k+3jk/L), twice the sum of their base-two logarithms is at most L+log₂L+log₂(e·ln 2/4)+o(1). Summing after replacing individual rank excesses by their maximum proves the claim. Absorbing an O(L) additive change of the rank into this denominator costs o(1).

Now let G be any graph avoiding both colors, with order n and deficit Δ=R(k,k)−1−n. For each fixed real C<2, if G has an odd-characteristic fit of rank r≤k+Ck/log₂k, then

    R(k,k)−n ≥ 2^[(1−C/2−o(1))k/log₂k].

In particular rank ≤k costs at least 2^[(1−o(1))k/log₂k] vertices below the true maximum. It suffices to treat Δ≤2^(Dk/log₂k) for any fixed D>1+|C|, since larger deficits already satisfy the conclusion. Its order is then at least 2^(k/2−O(log k)), so both the fixed-odd-prime exclusion and the determinant product bound for exponential-order avoiders apply. Gluing after deletion gives R(k−a,k−b)≤Δ+e+1. Choose t=ceil(2 log₂(Δ+e+2))+O(1), with a uniform positive constant large enough for the Erdős lower estimate R(t,t)>Δ+e+1 even at small t. Hence h≥k−2 log₂(Δ+e+2)−O(1). Since Δ is within the indicated range, h=k−O(k/log k), and the first-order polynomial-volume estimate is still uniform. The finite inequality gives

    (r−k+2 log₂(Δ+e+2)+O(1)) log₂p ≥ (1−o(1))k.

Every individual qualifying p≤O(sqrt(k ln k)) by the determinant bound. Substituting this and the upper bound on r gives log₂(Δ+e+2)≥(1−C/2−o(1))k/log₂k. The coefficient is positive, while e≤O(k²), so the same exponential lower bound holds for Δ+1=R(k,k)−n.
