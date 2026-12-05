# Free-ridge peeling with a fixed apex

Let X be an integral-acyclic n-dimensional original on m vertices. Let F₁,…,F_h be the first h facets in an elementary upper-dimensional free-ridge peeling, each with its chosen free ridge at the instant of removal. For a vertex a delete as many off-apex top faces as possible with globally free ridges, while retaining every top face containing a. Denote by c(a) the number removed. Then

`sum_a c(a) ≥ sum_(i=1)^h max(0,m−n−i).`

For F_i retain its dependencies, namely the earlier cofaces of its chosen ridge and their dependencies recursively. These facets, including F_i, are connected by ridge adjacencies and number at most i. A connected family of i simplices of dimension n uses at most n+i vertices, since one starts with n+1 vertices and each ridge adjacency adds at most one. Every vertex outside this dependency set can serve as an apex for the deletion of F_i: take the subsequence of the original peeling supported on its dependencies. All cofaces that blocked each chosen ridge belong to that subsequence by construction. For a single apex all its eligible deletions can be performed in the same original order, since additional prior removals preserve the required freeness. Summation gives the inequality.

An elementary collapse removing an off-apex top face and its globally free ridge lifts a physical unit minor for the smaller deletion/link top boundary to the larger one by the removed singleton row. With at most nine residual off-apex faces, W01's corank-nine criterion therefore completes X on the original vertices. W01's original theorem and the rank identification are cited in ../nine-vertex-codim-four/PROOF.md. The same lifting applies to any number of such collapses.

## Tetrahedra on nine vertices

Every binary-independent tetrahedral family of size at most 22 peels completely by the sharp closed-core result at `35e505a8ce6542e6885f8a2430b62a2f2958b786`. An original acyclic input has this binary independence. Five peeling steps supply at least 5+4+3+2+1=15 off-apex deletions in aggregate. Initially the total off-apex count over the nine vertices is 5f, where f is the number of tetrahedra. For f≤20 an apex thus reaches at most nine off-apex faces; the trivial cases f<5 use the initial corank directly.

For f=21 the sum of the nine residual counts is at most 90. If all are at least ten, then each is ten and every inequality in the five-step sum is tight. In particular the fifth dependency set uses eight vertices, hence comprises all five earlier-and-current tetrahedra. Its remaining vertex a can remove all five. There are exactly ten residual off-apex tetrahedra, so the number of original cap tetrahedra through a is at most 21−5−10=6.

Consider the set H of those ten residual tetrahedra on the eight nonapex vertices. The terminal off-apex deletion rule forces every triangle in exactly one H tetrahedron to be blocked by the tetrahedron formed by adjoining a. Each cap blocks one physical triangle. The actual relative top boundary has rows the remaining triangles and its ten signed columns span a primitive sublattice by exactness of the pair. Zero rows outside H have no effect.

If H splits into components under physical ridge adjacency, their relative top-boundary row supports are disjoint. The kernel of the next boundary then splits into relations on these disjoint supports. A rational matroid circuit is a dependence vector of minimal support and therefore lies in one block. Every component's corank is bounded by the number of top columns in that block, which is at most nine. W01's componentwise criterion applies. For connected H, a finite direct minor audit supplies a physical unit, as follows.

## Exact finite minor test

`apex_residue.cpp` roots at tetrahedron 0123 and branches on triangles currently appearing once. Either a triangle is marked finally exposed, excluding every other coface, or the algorithm adds the first prescribed new coface, with prior sibling choices excluded. One new vertex represents all as-yet-unused labels as adjacent tetrahedra share three points. If all currently single triangles are marked, connectivity of any proper final extension supplies an addition on a shared old triangle. Marked rows are deleted for binary independence testing at every partial stage; an old dependency on the remaining rows cannot be repaired by adding columns. The search permits any number of further cofaces of already shared triangles. At size ten it requires full binary rank after removing every single triangle. This is necessary because the actual integer image of the retained primitive columns is saturated and independent.

`canonicalize.cpp` orders vertex classes by their degree and sorted pair degrees. It searches all permutations within the remaining equal classes and compares full tetrahedron families. The final calculation in `physical_minors.cpp` uses the alternating simplex signs. For each subset I of k≤10 shared rows it computes the determinant on the first k columns by Laplace expansion. At ten rows it records whether that determinant is a unit. Over every larger row subset it takes the gcd of the maximal minors on the one-row deletions and propagates existence of an actual unit by disjunction. Rank ten and a primitive image are equivalent to gcd one. Every row of valence one is removed, and all ways of removing up to the remaining cap budget from the shared rows are tested. The integer recurrence is exact: minors have magnitude at most 2^10 by the column norm bound, and a ten-term cofactor expansion fits in a signed 32-bit word.

At six caps the generator visits 1,156,565 states and emits 1,798 presentations. They comprise ten isomorphism classes. Of 176 eligible row matrices, six have deficient rank and 170 have an actual unit minor. A separate Python replay with signed fraction-free Bareiss elimination found a unit determinant in every one of those 170 configurations. This establishes the original (9,3) assertion for f≤21; the unrestricted root remains open.

```sh
c++ -std=c++17 -O3 apex_residue.cpp -o apex_residue
c++ -std=c++17 -O3 canonicalize.cpp -o canonicalize
c++ -std=c++17 -O3 physical_minors.cpp -o physical_minors
set -o pipefail
./apex_residue 6 | ./canonicalize | ./physical_minors 6
```
