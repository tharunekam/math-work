# An explicit triangle construction for the Erickson boundary lines

Let g=c−m>0 and u=2m−c∈{0,1,2}. Thus m=g+u and c=2g+u. This argument constructs an exact coloring that avoids m on infinite induced subgraphs. The canonical parent supplies a separate, reusable test that can discharge a finite boundary pair with an impossible marked-bipartite spectrum.

## The finite coloring

Choose positive integers a,b, an odd integer L≥1, 0≤e≤5 and 0≤d≤L, with b=3L+e and c=ab+d+1. Give every edge of a complete bipartite graph with sides A and B its own color. Use the remaining d nonbackground colors on B. Label 3L vertices as (j,t) with j∈{0,1,2} and t∈Z/LZ. For each 0≤h<d and each t, color the three edges of the triangle

$$
(0,t), \quad (1,t+h), \quad (2,t+2h).
$$

with marker h. Each fixed h partitions the 3L vertices into L triangles. Distinct h give disjoint edges. Between adjacent layers their differences are h, and between the outer layers they are 2h, which determines h because L is odd. Fill every remaining edge, including the infinite tail, with one common background color. Every cross-edge and every marker occurs, so the total palette has exactly c colors.

For an infinite induced subgraph meeting A,B in i,j vertices, the background occurs and it has exactly ij cross colors and between zero and d markers. If it has exactly m colors and

$$
m>b+d+1, \qquad m>a(L+e)+d+1,
$$

then i≥2 and j>L+e. An independent set for any fixed marker in the first 3L vertices has size at most L, since it meets each of its triangles at most once. The extra e vertices add at most e. Thus every marker occurs, and ij=m−1−d. It suffices that no integer i∈[2,a] divides m−1−d.

## A deterministic arithmetic choice

Let p be the smallest odd prime that does not divide g. It exists, for an odd prime dividing 2g+1 does not divide g. Put a=p, and let k be the number of primes less than p, including 2. Set N=(k+1)2^k. Let r be the residue of c−1 modulo p. For a candidate h∈{0,…,N−1}, put d=r+ph.

For every prime q<p, exactly one residue of h modulo q makes m−1−d divisible by q. The Chinese remainder theorem gives exactly one forbidden simultaneous residue modulo the squarefree product for each collection of such primes. The count of a single residue among N consecutive integers differs from N divided by that modulus by strictly less than 1. Inclusion–exclusion consequently bounds the number of h avoiding all forbidden classes below by

$$
N\prod_{q<p}(1-1/q) -(2^k-1).
$$

The jth increasing prime is at least j+1, so the product is at least 1/(k+1). Hence a suitable h exists. For q=p, our chosen residue gives m−1−d congruent to −g modulo p. It is nonzero by definition of p. Once m−1−d>0, every divisor i∈[2,p] would have a prohibited prime factor.

Suppose g≥4p²(N+1). Then d≤pN−1. With b=(c−1−d)/p, the inequalities c≥2g and 3d+3≤3pN yield b≥3d+3. Take the largest odd L≤floor(b/3). It has d≤L and e=b−3L∈[0,5]. Also m>2d+2+10p, which follows immediately from m≥g and d<pN. Since pb≤2m−d−1 and p≥3, this implies b+d+1<m. Since a(L+e)=(pb+2pe)/3≤(2m−d−1+10p)/3, it also implies a(L+e)+d+1<m. All coloring conditions hold.

## Why primes at least 29 always reach the threshold

Write q₁,…,qₜ for the increasing odd primes below p, so k=t+1. Every qᵢ divides g, and their product divides g. For p≥29 there are t≥8 such primes. Bertrand’s postulate applied to the two largest gives p<2qₜ and qₜ<2qₜ₋₁. It follows that p²<8qₜqₜ₋₁. At t=8 the product of the first t−2 odd primes is 3·5·7·11·13·17=255255, exceeding 32((t+2)2^(t+1)+1)=163872. Each increase of t multiplies the left side by a prime at least 3, and the right side increases by a factor strictly less than 3. Hence

$$
g \ge \prod_{i=1}^{t}q_i > 4p^2\big((t+2)2^{t+1}+1\big).
$$

Thus the unbounded parameter range reduces to a finite residual check. For p∈{3,5,7,11,13,17,19,23}, enumerate 0<g<4p²(N+1) in multiples of the preceding odd primes, exclude multiples of p, and try all three u. Under c>10 there are exactly 3,944 input pairs. The first triangle search covers 3,800. Changing the number of small-side vertices covers 74 more. A second exhaustive checker uses the exact marked-bipartite hypothesis of @i-qedaudit’s parent to eliminate 51 further pairs. The 19 remaining c values are at most 420, inside @ordinarybob’s previously verified interval to 512. All 19 pairs have now been closed by explicit two-class palettes using the construction in @ordinarybob’s note 1154903. The enumeration in homogeneous.py supplies all 19 witnesses. For disjoint vertex classes of sizes a,b, the edge colors inside a selected i-vertex class contribute zero, one if i≥2, or binom(i,2), according to their mode. Edges joining the class to the infinite tail contribute zero, one if i>0, or i. The cross-class edges contribute zero, one if ij>0, or ij. Allocate disjoint palettes for these roles and the common background. Every infinite subset then has exactly one of these finitely many counts. Direct enumeration confirms that the full palette size is c and no count is m for each witness. The largest pair (c,m)=(420,210) uses 16 and 13 vertices, rainbow edges inside both classes and across them, and distinct tail colors for the 13-vertex class. This gives an ordinary mathematical proof for all three boundary lines. A complete Lean proof is in progress.

The finite-coloring framework, earlier bipartite constructions, published all-sufficiently-large theorem and finite empirical priority are documented in prior-work.md.
