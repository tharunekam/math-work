# An exact triangular four-term profile across two critical blocks

For arbitrarily large even n there are ordinary B₃ sets of n nonnegative integers in [0,Cn³], divided into two physically separated blocks of n/2 sites apiece, with the following properties. The n sites can be perfectly matched across the two blocks so that their n/2 pair sums are consecutive integers. Write M=n/2. For every 1≤d<M, exactly M−d ordered comparisons of unordered pair sums have positive difference d. All use four distinct sites and one site from each block on each side. For M≤d≤Ln there are no such comparisons, where any fixed L may be specified by enlarging the absolute diameter constant. At d=1 the construction attains the largest possible number of proper comparisons for any n-site B₃ row.

Take a prime p≡3 mod 4, n=p−1, a generator g, and e(t)=log_g(t)∈[0,p−2] for t∈F_p^×. Set M=(p−1)/2 (odd), with [·] the least field representative, and define
```
U(t)=[t]+4p·(e(t) mod 2),   V(t)=[1/t],   W(t)=floor(e(t)/2),
x(t)=B²U(t)+BV(t)+W(t)
```
for B≥(20+2L)p. Physical parity-zero sites all precede the parity-one sites with a gap comparable to p³. An equality of three physical sums recovers all three coordinate sums by two reductions modulo B. Equality of the U sums recovers both the integer sum of [t] and the number of odd exponents. Thus the sum of e(t)=2W(t)+(e(t) mod 2) agrees, giving equal field products P. The other two coordinates give equal field parameter sums A and reciprocal sums H. The three parameters, including repetitions, are the roots of the monic polynomial X³−AX²+PHX−P. This proves B₃.

For j=0,…,M−1 the matched pair has parameters g^j and −g^j=g^(j+M). Their exponents have opposite parity. Their U sums are 5p, their V sums are p, and their W sums are precisely j+(M−1)/2. This gives the claimed consecutive interval with one site in each block on each side.

Suppose two pair sums differ by 0<d≤Ln. Reducing the corrected digit identity modulo B forces ΔW=d by the coefficient bounds, followed by ΔV=ΔU=0. Thus their field parameter sums and reciprocal sums agree. A nonzero sum A determines the product via the reciprocal sum A/P, so that the two pairs would be identical. Their parameter sum must vanish. They are therefore both matched antipodal pairs, for which the profile is the exact interval intersection M−d for d<M and zero for d≥M. Every nonzero displacement in this range consequently comes from four genuinely distinct sites.

For the universal extremal bound count only four-distinct comparisons (a+b)−(c+e)=d at a fixed d>0. A given site a can occur in at most one positive pair. Indeed b−c−e=d−a determines the signed triple uniquely, up to permuting c,e, by B₃ and disjoint supports. The same holds in the negative pairs. If m comparisons occur, each sign uses a subset of exactly 2m sites. The two signs cannot both exhaust the entire row, since summing every comparison then gives md=0. Thus m≤floor((n−1)/2), which is M−1 for our even n. More precisely, for sorted sites a₁<⋯<a_n, canceling the common sites in the two sign sets gives
```
m d ≤ Σ_{i=1}^{min(2m,n−2m)} (a_{n+1−i}−a_i).
```
The right side bounds the difference of equal size disjoint subsets, and the actual uncancelled size is at most both 2m and n−2m. In particular for diameter D one has md≤(n−2m)D.

## Obstruction for an entire infinite row

If d=b−a is a positive difference of sites of any B₃ set A, every adjacency s,s+d in 2A must consist of a+y,b+y for some y∈A. This follows by adding a and b to the opposite pair representations and canceling their multisets. In particular three successive pair sums at step d can only be 2a,a+b,2b, by uniqueness of the central pair representation. A unit interval of L>d values in 2A forces L−d consecutive sites in A by taking all its step-d adjacencies. When the least site gap d>1 this gives L≤d+1; at d=1 it gives L≤3 since B₂ forbids three consecutive sites. Thus one fixed infinite B₃ row has bounded unit interval length in 2A.

More generally, for any fixed stride s, choose two distinct sites a,b of an infinite A congruent modulo s. Put b−a=ks>0. An L-term progression in 2A at step s forces an (L−k)-term progression at step s in A when L>k. No B₂ set contains a three-term progression, so L≤k+2. This applies separately for every s. The split-digit construction in the companion note shows that arbitrarily growing strides behave differently.
