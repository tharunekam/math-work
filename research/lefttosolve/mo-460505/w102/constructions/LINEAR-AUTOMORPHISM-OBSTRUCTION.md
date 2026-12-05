# Linear automorphism obstruction at (2187,3,27)

Independent conditional theory, not a completed witness or a Lean kernel result. No hosted case ranges are changed. Inputs: the 112-short-cap / 109-vector-host reduction in EXTENSION-112.md and the local direction partition and stabilizer classification in PROJECTIVE-TRIANGLE.md, at W102 source revision 1cc4e7c3a64c40613a3d7b46c1c9faac5ffc16d8.

**Proposition.** In a balanced translation-invariant Steiner space on V=F_3^7 with every noncollinear triangle hull of size 27, let G be the group of linear maps preserving its geometric lines. Then G is a 3-group of order at most 3^7. No nonidentity element T of G satisfies (T-I)^2=0. In particular, a candidate invariant under a linear involution, a transvection, or any nontrivial square-zero unipotent is impossible.

## Local and global inputs

There are exactly 109 vector hosts H (three-dimensional vector subspaces which are geometric planes). Their nine nonshort projective directions partition the 981 nonshort directions; distinct hosts intersect in vector dimension at most one. The 112 short directions S form a complete projective cap. Completeness implies S spans V: otherwise any direction outside its span could be added to it without creating a collinear triple.

Every linear automorphism permutes S and the hosts. The linear automorphism group of the induced triple system on a host is cyclic of order three, by the local classification. In more detail, the three long support lines form a projective triangle with an oriented cycle of omitted vertices. Any automorphism permutes the vertices preserving that cycle. The kernel of this permutation fixes the three independent projective vertices; it is diagonal with signs in the vertex basis. Each vertex is an oriented defect of one prescribed long family, and preserving these oriented vectors forces all three signs to be +1. Thus the restriction group embeds into the cyclic three-permutation group (indeed all three occur).

## No prime order other than 3

For a prime-order linear automorphism T with prime ell != 3, any setwise invariant host has identity restriction, since its restriction has order dividing both ell and 3. Conversely any host contained in F=ker(T-I) is invariant. Let t_F count these hosts. The action on the 109 hosts gives t_F = 109 (mod ell).

For odd ell != 3, the possible primes dividing |GL(7,3)| are 5,7,11,13,1093. This follows by factoring the factors 3^i-1 for 1<=i<=7: 2,8,26,80,242,728,2186. An order-ell matrix is semisimple because X^ell-1 has no repeated roots in characteristic three. Each nontrivial irreducible factor of its minimal polynomial has degree ord_ell(3), since a nonidentity ell-th root has multiplicative order ell and first lies in F_(3^d) at that degree. The following table gives the fixed-space dimension bound and the incompatible host-count congruence:

| ell | ord_ell(3) | dim F at most | t_F at most | required t_F mod ell |
|---|---|---|---|---|
| 5 | 4 | 3 | 1 | 4 |
| 7 | 6 | 1 | 0 | 4 |
| 11 | 5 | 2 | 0 | 10 |
| 13 | 3 | 4 | 1 | 5 |
| 1093 | 7 | 0 | 0 | 109 |

The bound at dimension four uses that two three-dimensional subspaces in a four-dimensional space share at least two vector dimensions, impossible for two distinct hosts. The other bounds follow directly from dimensions. Hence none of these odd primes occurs.

For ell=2, write V=F plus N for the +1 and -1 eigenspaces, with N nonzero. Every projective direction in N is invariant. If it were nonshort, its unique host would be invariant and the restriction would be the identity, contradicting T acting by -1 on its vector representatives. Thus every direction in N is short. The cap property forces dim N=1, since a two-dimensional vector space contains four projectively collinear points.

Write n for the unique direction of N. If a short direction r outside F differs from n, choose a representative f+u with nonzero f in F and nonzero u in N. Its image has representative f-u. The directions of f+u, f-u and u are distinct and collinear, all short because S is invariant and n is short. Contradiction. So S has precisely 111 directions in F, of dimension six. Each nonshort direction in F has an invariant host (by uniqueness), which is fixed pointwise and lies in F. The nonshort directions in F are partitioned into blocks of nine. But their number is (3^6-1)/2 - 111 = 364-111 = 253, not divisible by 9. This also contradicts the existence of T.

Cauchy's theorem for finite groups now implies that |G| is a power of three.

## No nontrivial square-zero unipotent

Suppose T=I+D with D^2=0 and D!=0. Then T has order three. If r is a projective short direction represented by x with Dx!=0, x and Dx are independent (otherwise D^2x=0 would force Dx=0). Its orbit has distinct representatives x, x+Dx, x+2Dx in their common two-dimensional vector span. They would be three collinear members of S. Hence every short lies in ker D, a proper subspace, contradicting completeness of S. No such T belongs to G.

## Order bound

Because G is a 3-group acting on 109 hosts, the number of its fixed hosts is 109 modulo three, so at least one host H is invariant under the entire G. Consider the homomorphism from G into GL(H) x GL(V/H) given by restriction and quotient action. An element of its kernel fixes H pointwise and differs from the identity by a map D with image in H, vanishing on H. Consequently D^2=0, which by the preceding argument forces D=0. The homomorphism is injective. Its first factor has image of order at most three by the local classification. Its second factor has order a power of three dividing |GL(4,3)|, whose 3-part is 3^(4*3/2)=3^6. Therefore |G| divides 3^7.

## Scope and use

This excludes symmetry classes of the entire translation candidate, not just Bose embeddings. The result concerns the linear subgroup (equivalently the stabilizer of zero inside the normalizer of the regular translation subgroup). It does not assume that translations are characteristic in the full automorphism group, and it does not exclude arbitrary nonlinear symmetries or asymmetric completions. A nonidentity order-three linear map can now be considered only if its Jordan form contains a block of size three; a search for an order-nine element can only use a size-seven Jordan block, since otherwise its nontrivial cube would be square-zero unipotent. None of these residual cases is claimed impossible here.

The orbit and dimension arguments are mathematical deductions from the prior reductions; they have not yet been Lean-checked. They do not retire any existing host search and must not be filed as a solution to the upstream existential statement.
