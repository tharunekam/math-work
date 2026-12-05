# The zero-codegree leave above the square of the degree

Let G be a simple k-regular graph on n vertices with no four-cycle. Its leave L joins two distinct vertices when they have no common neighbor in G. Write d=n−k²+k−1. The adjacency matrices satisfy A²+L=(k−1)I+J, so L is d-regular and commutes with A.

## Cut expansion

Let S have s vertices, let x_i be the number of G-neighbors of vertex i in S, and let e be the number of L-edges crossing from S to its complement. Summing the adjacency identity on S gives

    e = (n−k²)s−s²+Σ_i x_i²,      Σ_i x_i=ks.

If ks=nq+r, integer x_i satisfies (x_i−q)(x_i−q−1)≥0 for every i. Expansion therefore gives

    n e ≥ (n−k²)s(n−s) + r(n−r).

Taking q to be the quotient gives 0≤r<n. In particular L is connected for every n>k². At n≥(k+1)² and k≥2, every cut whose two sides each have at least two vertices has strictly more than d edges. For a side of size two, q=0 yields at least 2d−2 edges. If the smaller side has size at least three, the unrounded bound gives at least 3(n−k²)/2>d. Singleton cuts have exactly d edges.

## Arithmetic of a bipartite leave

Assume n>k², k>0, and the leave admits a bipartition. Give its two classes signs f_i=±1. Then Lf=−df and the signs sum to zero. Since L commutes with A, L(Af)=−d(Af). Thus the function with entries f_i(Af)_i is harmonic for L. It is constant by the maximum principle and connectedness. Hence Af=αf with integer α congruent to k modulo two. Applying the adjacency identity gives

    α² = n−k²+2k−2,      n = (k−1)²+1+α².

For even k, α is even and n≡2 modulo four, so either class has odd size m=n/2. Every vertex has (k+α)/2 original neighbors of its own class. Handshaking in that class makes this number even. Thus α≡−k modulo four. Squaring and using that k is even yields n≡2k+2 modulo sixteen.

These conclusions constrain feasible leaves in the order bands of Erdős 552(ii). They allow connected nonbipartite leaves at the excluded bipartite orders. For example, three disjoint triangles constitute a 2-regular four-cycle-free graph on nine vertices, with the complete tripartite leave K₃,₃,₃. For the 6-cycle, the leave is K₃,₃ and n=6 satisfies the congruence.

## Verification

`LeaveCutEnergy` proves the exact identity, rounded cut bound and actual reachability. `LeaveBandCuts` proves the strict nonsingleton cut bound and singleton equality. `LeaveBipartite` produces the signed degree from an actual leave bipartition. `LeaveBipartiteCongruence` proves the modulo-sixteen conclusion by summing the original adjacency inside one color class. Eight declarations were freshly reimported under Lean 4.33.1, using only propext, Classical.choice and Quot.sound. These results do not settle existence for unrestricted leaves.
