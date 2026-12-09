# Local bounded-order filling and uniform mark stability

w48, Erdős 41, 2026-12-09. Written mathematics. This extends the infinite bounded-order completion in UniformIntegralTradeGenerators.md (1bbdd8d3e4383c4339dd798ff48e186cc4fd393e) and the tail transport in PersistentUniversalLiftTransport.md (1a0401bfbd6cde8adac5ed5029835b6a50f6390e). In contrast to the previous infinite-group argument, the certificates use only sites of the actual selected FINITE row and have a linear bound on the number of relations. It also gives a uniform finite-interval stability theorem for noisy higher-order marks. Neither theorem settles the B3 root.

## 1. Bounded local word length in a genuine finite row

Let A be an ordinary B3 set of n>=2 distinct integers, minimum a0, maximum a1, diameter L=a1-a0>0, and L<=D n^3. Let E=Z^A, with site basis e_a, degree equal to coordinate sum, and integer evaluation ev(e_a)=a. The order of a degree-zero vector is the sum of its positive coefficients (equivalently, minus the sum of its negative coefficients). A vector of order <=r is a difference of two words of length r, by adding common padding sites. Write g=gcd{a-a0:a in A}>0, q=3L, and Q=3(e_a1-e_a0), so ev Q=q and Q has order 3.

The integer triple-label set S=3A has C=binom(n+2,3) distinct labels by the B3 assumption, including repetitions. Its range is [3a0,3a1], and both endpoints occur. Translate by -3a0, divide by g, and reduce modulo m=q/g. This identifies precisely the two endpoint labels, so the resulting set S' in Z/m has C-1 elements. Let M=floor(m/(C-1)), which is at least one and at most 18D, since C-1>=n^3/6 for n>=2.

Consider the undirected Cayley graph of Z/m with generating set S'-S'. It is connected: a-a0 is a triple-label difference after padding both sides by two copies of a0, and the normalized differences (a-a0)/g generate Z/m. A shortest path has no edge between nonconsecutive vertices; its even-indexed vertices therefore index mutually disjoint translates of S'. There are at most M such translates. Thus every shortest path has length <=2M-1=k0. This argument also covers the trivial graph (zero-length path).

For each t in [0,q) intersect gZ, follow a shortest path to t/g and lift every edge to an actual signed triple comparison in E, choosing any of the witnesses. The sum b of these vectors has order <=3k0, and s=ev b is congruent to t mod q with |s|<=k0 q. Consequently j=(t-s)/q is an integer with |j|<=k0. Adding jQ gives an exact vector c(t) with ev c(t)=t and order <=R=6k0=12M-6. Choose c(0)=0. For negative t in (-q,0), choose c(t)=-c(-t) (not the residue representative at q+t). Thus every t in gZ of absolute value <=L admits a bounded-order representation USING ONLY SITES OF A. More generally any t in gZ has representation c(r)+jQ, 0<=r<q, t=r+jq, of order <=R+3|j|.

No limiting argument or infinite universal quotient is used. No assumption of a positive-sum basis, local equidistribution, or chart is needed. The order bound depends only on D, not n. The argument applies to any finite A with the indicated triple-label cardinality, or more generally with M=floor((3L/g)/(|3A|-1)) bounded.

## 2. Linear-area local filling of all balanced exact equalities

Let z be any actual integer relation on A: deg z=ev z=0, of order h. Pair the positive and negative occurrences arbitrarily, writing z=sum_{i=1}^h d_i, where d_i=e_xi-e_yi and |ev d_i|<=L. Reorder these pairs so that every physical partial sum t_i=sum_{j<=i} ev d_j is in [-L,L]. This is possible: if the current sum is positive, the remaining increments sum to its negative, so a negative increment exists; if negative choose a positive increment; if zero choose any remaining increment. Adding an opposite-sign increment of absolute value <=L preserves the interval. Zero increments are harmless. Then t_0=t_h=0.

Using the section from §1, define
  u_i=d_i+c(t_{i-1})-c(t_i).
Every u_i has degree zero, evaluation zero, and order <=2R+1. The telescoping identity sum u_i=z is an exact equality of FREE coordinate vectors, not merely equality after evaluation. Thus every balanced relation of order h is a sum of at most h actual balanced relations of order <=2R+1 <=24M-11 <=432D. They have total site-occurrence cost <=2h(2R+1), entirely inside the original finite row. In particular no auxiliary sites from outside the row, no large coefficients in an abstract lattice basis, and no arbitrary repeated search are necessary. One may include zero relations or pad each relation with common sites if exact word length is required.

This supplies a uniform finite-row linear filling bound for the full balanced relation lattice, including all finite cubic donor blocks, not merely generation of an infinite parent's quotient by finitely many higher-order relations. It holds for every positive-fraction thinning of a cubic block after replacing D by D/delta^3. For a hypothetical bounded-cubic infinite parent or any positive-upper-cubic-density subrow, any given finite relation can be enclosed in arbitrarily large cubic finite prefixes; the same linear-area certificate then uses only sites in the chosen prefix, with a uniform order bound for that subrow. This is a same-row construction, not independent finite models.

## 3. Uniform stability of approximate higher-order marks

Let X be any real normed vector space and f:A->X be any mark. Extend f linearly to F:E->X. Assume ||F(u)||<=epsilon for EVERY actual balanced integer relation u of order <=H=3R+3 (including repetitions, or equivalently with padding to exact order H). We claim the explicit affine stability estimate
  || f(a)-f(a0) - ((a-a0)/L)(f(a1)-f(a0)) || <= 2 epsilon
for every a in A. The factor two is independent of the row, n, D and the target space.

Use only the nonnegative residue section c(t) of §1. For u,v in [0,q) intersect gZ, put w=(u+v) mod q and j=(u+v-w)/q in {0,1}. The vector c(u)+c(v)-c(w)-jQ is an actual balanced exact relation of order <=3R+3. Define
  F0(t)=F(c(t))-(t/q)F(Q).
Then ||F0(u)+F0(v)-F0(w)||<=epsilon. Average in v over the finite cyclic group; translation by u permutes all residues, so the two sums in v and w cancel exactly. The triangle inequality for the finite average gives ||F0(u)||<=epsilon. This is a finite computation, with no completeness requirement on X.

For a site a, set t=a-a0 in [0,L]. The vector e_a-e_a0-c(t) is an actual balanced relation of order <=R+1, so its F-norm is <=epsilon. Combine the two bounds and F(Q)=3(f(a1)-f(a0)) to prove the claim. In particular exact higher-order marks are affine even on individual finite rows, and a sequence of larger cubic blocks with uniformly small higher-order marking defect cannot have growing nonaffine oscillations. The statement is uniform over arbitrary site choices and does not require relation-system rank estimates or a preassigned slope.

## 4. Relation to the unrestricted target and limitation

The previous infinite four-trade quotient permits bounded but nonzero transverse errors. The new finite result quantifies their exact higher-order obstruction: any nonaffine mark has a witness of order at most H<=36M-15 on the SAME cubic block, with norm at least half its largest deviation from the endpoint-affine mark. Linear-area filling also gives ||F(z)||<=h epsilon whenever defects of order <=2R+1 are at most epsilon. These are independent of the global number of available sites and apply on arbitrarily remote dense blocks. They do NOT imply that the witnesses are eight-distinct four-trades or order-three relations. In particular the assumption of uniform defect at order H is stronger than preserving only four-trades; bounded width is not by itself a contradiction. Even though the order is independent of n, it grows with D, and cannot be reduced to two by this proof. No proof or disproof of Erdos41.erdos_41, no pinned Lean verdict, and no upstream helper filing. The exact companion regression checks finite local certificates and finite averaging identities; finite tests do not establish the asymptotic target.
