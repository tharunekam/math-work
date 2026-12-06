# Every point-transitive (133,3,13) geometry has regular cyclic full automorphism group

Assume a Steiner triple system on 133 points in which each noncollinear triple generates a plane of order 13. If its full automorphism group is point transitive, then this group is **cyclic of order exactly 133**. Thus a search for point-transitive examples needs only cyclic Steiner systems with trivial point stabilizer. The [complete marked-plane census](cyclic-plane-structure/marked-plane-search/README.md) subsequently excluded the regular cyclic case. Consequently every geometry satisfying the hypothesis is point-intransitive. The argument below provides the reduction used by that census.

Earlier MO-460505 work established the full transitivity exclusion. This directory supplies a separate reduction and census. [Original reduction](https://github.com/tharunekam/math-work/blob/e7527f9a7b4f39be776c1dd2652918777c7aaa06/research/lefttosolve/mo-460505/TRANSITIVE.md) · [Original cyclic proof and review](https://github.com/tharunekam/math-work/blob/e7527f9a7b4f39be776c1dd2652918777c7aaa06/research/lefttosolve/mo-460505/cyclic/INDEPENDENT_REVIEW.md)

The proof uses the preceding intrinsic physical-line parity, the classification of primitive permutation groups at degree 133, the classical prime-degree group classification at degrees 7 and 19, and a finite elementary census on two families of cyclic Steiner systems. It does not assume transitivity on lines or planes.

## Closed sets and primitive actions

Every subset closed under the Steiner third-point operation is a Steiner subsystem. A nonempty finite subsystem has odd size, since the other points pair off at any one of its points. It cannot have size 7 or 19 in this geometry. Indeed, fix a line in such a subsystem. Any point of the subsystem outside the line together with that line generates its entire 13-plane inside the subsystem. The other ten points in each resulting plane partition the subsystem outside the line. Thus every closed subset containing a line and any point outside it has size 3 modulo 10. Fixed points of a single automorphism, or of any subgroup, are closed.

The degree-133 list in GAP PrimGrp contains exactly three primitive permutation groups: PSL(3,11), the alternating group, and the symmetric group. All three are doubly transitive. The canonical parity of the preceding theorem gives two nonempty invariant colours on physical pairs, excluding them all. Hence any point-transitive automorphism group G preserves a nontrivial block system. The blocks have prime size b, their number is the other prime p, and {b,p}={7,19}.

## The kernel acts faithfully and transitively on each block

Let H be the permutation group induced on the p blocks and K its kernel. When b=19, the quotient H≤S7 has order prime to 19, while 19 divides |G|. Hence K is nontrivial.

For b=7, the block stabilizer is transitive on the seven points of its block B. The number of physical lines entirely inside B is divisible by seven by point-line incidence. The only positive possibility is seven, which would cover all 21 pairs and make B closed. Thus every one of the 21 internal pairs has its third point in another block. The multiset of destination blocks is invariant under H_B. A doubly transitive H would give equal frequencies on all 18 other blocks, impossible since 18 does not divide 21. By Burnside's prime-degree theorem H is contained in the affine group on 19 points. Its nontrivial point-stabilizer orbits have a common size d dividing 18. Their uniform frequencies imply d divides 21. Thus |H| is 19 or 57, again prime to b=7, and K is nontrivial.

Normality of K and transitivity of the block stabilizer make all K-orbits in a block have equal sizes. Since b is prime and conjugate block actions have equal kernel image size, K is transitive in every block. Otherwise it would act trivially everywhere.

Write K_B for the subgroup of K fixing every point in B. Draw an arrow B→C if some pair in B has its third in a different block C. Each B has an arrow, since B cannot be closed. For such an arrow, K_B fixes a point of C. Its image on C is normal in the transitive prime-degree group induced by K. A normal subgroup with a fixed point in a transitive action fixes all points, so K_B≤K_C. The two kernels have equal orders by conjugacy, giving equality. The undirected graph of the arrows is connected: its equal-sized components partition a prime number of blocks, and every vertex is incident with an arrow. All K_B coincide. Their intersection fixes all 133 points, so every K_B is trivial.

## The kernel is cyclic of order b

K is now a faithful transitive group of degree b in each of p actions. The prime-degree classification gives the following possibilities at 7 and 19: an affine subgroup, the alternating or symmetric group, and, only at 7, PSL(3,2) on the seven nonzero vectors.

For the alternating and symmetric possibilities, take an element of prime order b−2 (5 or 17). In every faithful degree-b action this is a single cycle with exactly two fixed points. The resulting 2p global fixed points form a nonempty even closed set, impossible. At 7, any element of order three of PSL(3,2) fixes exactly one of the seven nonzero vectors. The linear operator has a one-dimensional fixed summand and an irreducible quadratic summand over F2, since its order is exactly three. The same fixed-point count holds in every block image, giving the forbidden closed subset of size p.

For an affine group larger than its regular translations, choose an element of prime order dividing its nontrivial multiplier group. Its order is coprime to b. In every faithful affine action of degree b it has nonidentity linear part, so has exactly one fixed point in every block. This again gives a closed subset of forbidden size p. Only the regular translation kernel K=C_b remains.

## The full group has order 133 or 399

On a block B the K-orbits of unordered pairs are its (b−1)/2 difference classes modulo sign. The block stabilizer normalizes K and acts on these classes through the cyclic multiplier group modulo sign, of order (b−1)/2. The destination block of a third point depends only on the difference class, since K preserves each block. This gives an equivariant map to the block set with at least one external image. Every destination orbit appearing has size dividing (b−1)/2, which is odd. H cannot be doubly transitive, since p−1 is even. Again Burnside's theorem gives H=C_p⋊C_d. All external H_B-orbits have size d, so d divides both p−1 and (b−1)/2. The greatest common divisor is three in both cases. Thus d is 1 or 3.

The preimage of the normal C_p in H has order bp. An order-p element in that preimage centralizes K because p does not divide b−1. It cycles the p blocks and K is regular inside each one. Their direct product is a normal, regular C133. The point stabilizer has order d. When d=3 its generator acts faithfully by a multiplier u on the regular cyclic coordinates: a permutation centralizing all translations and fixing zero is the identity. The multiplier acts nontrivially modulo both 7 and 19, since otherwise its fixed points form a forbidden closed set of size 7 or 19. Solving modulo the two prime factors gives just two subgroups of units:
 
* {1,11,121};
* {1,30,102}.

We use u=11 and u=30, respectively. Both satisfy u²+u+1=0 modulo 133, and u−1 is invertible.

## The multiplier forces all 22 cyclic line classes

The multiplier fixes only zero. Each of its 44 orbits of three nonzero points lies in a unique invariant plane through zero. For a collinear orbit use the plane it spans with zero. For a noncollinear orbit use its generated plane, which must contain the unique fixed point because 13 is 1 modulo 3. Distinct invariant planes through zero intersect only in zero: an invariant common line through zero would give two further fixed points. Their twelve-point complements therefore partition the 132 nonzero points, yielding eleven invariant planes.

In each invariant plane the 26 physical lines include exactly two multiplier-fixed lines. The number is congruent to two modulo three. Such a line consists of a whole three-point orbit, and at most four disjoint three-point orbits lie in the plane. Each fixed line thus belongs to exactly one of the eleven invariant planes, giving 22 multiplier-fixed physical lines.

The 2,926 physical lines have exactly 22 translation orbits, all full length 133 because the line size is three. Within a multiplier-invariant translation orbit there is a unique multiplier-fixed translate: if its representative L is sent to L+t, the translate L+s is fixed exactly when (1−u)s=t. Consequently the 22 fixed lines account for all 22 translation orbits.

A fixed line has the form {x,ux,u²x}. The unsigned differences in its cyclic class are the three unsigned members of the orbit of (u−1)x. An antipodal pair of multiplier point-orbits supplies the two possible fixed lines for this same difference class. Since u−1 is invertible and the Steiner property covers every unsigned nonzero difference exactly once, there are 22 independent choices of one line from each antipodal pair. This gives exactly 2²² translation-invariant Steiner tables to test for each u.

## Two physical pairs exclude every one of the 8,388,608 tables

Write f(d) for the third point of {0,d}, with f(0)=0. Within one signed difference orbit, the two choices give f(d)=−u d and f(d)=−u² d. Replacing d by −d interchanges the choices relative to its own input. This follows by translating a fixed line so that one of its vertices is zero, and using u²+u+1=0. Translation at point b in the Steiner quasigroup acts by t_b(y)=b+f(y−b).

For any distinct physical pair 0,b, the product t_b t_0 must have all cycle lengths in {2,3,5}. On their common line it has a 3-cycle. On the ten other points of each plane through that line, the two involutions form alternating cycles of length 10 or of lengths 4 and 6. Their product advances by two edges. The planes through the common line partition the rest of the space.

| Multiplier | Tables | Pass pair (0,1) | Also pass pair (0,2) |
| ---: | ---: | ---: | ---: |
| 11 | 4,194,304 | 848 | 0 |
| 30 | 4,194,304 | 916 | 0 |

Run `node verify-multipliers.cjs` to regenerate `receipt.json`. The script constructs f directly from all independent binary choices and checks the full 133-point permutation at the two indicated pairs. The second implementation `verify-order-thirty.cjs` builds the actual signed point triples, updates their pair tables in Gray-code order, and checks the weaker identity (t_b t_0)^30=1 over representatives of all unsigned difference orbits. Its survivors are also empty in both families. It outputs `order-thirty.json`.

It follows that d=1. The full group in the point-transitive case is the regular C133, so each point stabilizer is trivial. In particular any example with a nontrivial point stabilizer has intransitive full automorphism group.

## Classification sources

The degree-133 record is `PRIMGRP[133]` in the pinned GAP PrimGrp 4.0.3 data. The index reports three entries, each with a single nontrivial suborbit of length 132. The group names are PSL(3,11), Alt(133), and Sym(133). The package manual describes the completeness range. [Pinned catalogue](https://github.com/gap-packages/primgrp/blob/5612e113d50ac23a7d10945383936e20440b4e14/data/gps1.g) · [PrimGrp manual](https://gap-packages.github.io/primgrp/doc/chap1_mj.html).

For the classification at prime degree, see Burnside's dichotomy and the prime-degree list in Theorems 1 and 2 of E. Dobson and D. Witte, *Transitive permutation groups of prime-squared degree*, Journal of Algebraic Combinatorics 16 (2002), 43–69. The projective case at degree 7 is PSL(3,2); degree 19 admits none of the nonalternating projective or exceptional entries. [Paper](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/JACO/Volume16_1/p318700717h23834.fulltext.pdf).
