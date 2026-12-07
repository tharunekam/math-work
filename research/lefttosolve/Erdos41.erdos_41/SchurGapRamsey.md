# Joint Schur-gap tests and the multicolour Ramsey number of a triangle

A finite palette of k additive triples (α_j,β_j,γ_j) of positive real scales is tested on all pairs of n distinct real source sites. A pair passes test j when its distance times each of the three scales is a gap of an arbitrary fixed ordinary B₃ target B⊂ℝ. Write R_k(3) for the diagonal k-colour Ramsey number of a triangle, r=R_k(3)−1, and t_r(n) for the number of edges of a balanced complete r-partite graph on n vertices.

At most t_r(n) source pairs pass at least one of the k tests. For fixed k the proportion passing none is at least 1/r−O_k(1/n). The bound holds with the full gap spectrum of an infinite target and includes pairs of an arbitrary bounded interval of a single infinite B₃ row. It is the exact uniform bound for every k and n, attained with integer sites and integer multipliers. For k=1 the limiting guaranteed proportion is 1/2. For k=2 it is exactly 1/5; the red five-cycle and its blue complement avoid monochromatic triangles, while among six vertices a vertex has three neighbors in one colour and yields a monochromatic triangle in one of the two colours.

## Upper bound and a same-palette realization

By *SchurGapMantel.md* each tested graph is triangle-free. Colour each edge of their union by any test it passes. A clique of size R_k(3) in the union would contain a monochromatic triangle. Turán's extremal theorem therefore bounds its edge count by t_r(n).

For any k consider the single fixed collection of positive integer triples

    (3·128^j, 8·128^j, 11·128^j),       1≤j≤k.

For every collection E₁,…,E_k of k triangle-free graphs on [n], even with intersecting edge sets, there is an ordinary B₃ integer row whose first n sites are the source vertices and whose j-th tested graph is exactly E_j. Work in a free abelian group with source coordinates e_i. Give each present edge ij of colour h its own independent tag f_(ij,h), and attach the three sites

    f_(ij,h) + u·128^h(e_j−e_i),       u∈{0,3,11},  i<j.

An equality of triple sums yields a balanced weighted source graph on at most three edges, by the tag counts and pairings in *SchurGapMantel.md*. Its weights now lie in {1}∪⋃_(j=1)^k 128^j{3,8,11}. Distinct colour scales give disjoint weights. The only Schur relations among all weights are the monochromatic 3·128^j+8·128^j=11·128^j. Indeed the coefficient sums in every radix-128 position are at most 22. A two-edge cancellation happens in a single tag block or in the source. Three parallel edges cancel only by the evident chain within a single tag. A triangle has equal weights throughout and would be a monochromatic source triangle, except for weight 1 where the untagged terms agree. This proves ordinary B₃.

Represent the independent coordinates by distinct powers of 128^(k+1), with all source coordinates first. Residual coefficients in any equality of triple sums have absolute value ≤66·128^k, so the specialization preserves the proof by reduction modulo the radix. The same reduction shows that a gap 11·128^j(e_b−e_a), with a<b, requires the tag belonging to that precise pair and colour. Such a tag supplies all three required gaps. No extra tested edges appear. Thus the collection (E₁,…,E_k) on the ordered prefix is recovered exactly.

On a clique of r vertices take a k-colouring without a monochromatic triangle. Blow the r vertices up to independent sets with sizes differing by at most one and give each cross pair the colour of its base edge. Every colour graph is triangle-free and their union has exactly t_r(n) edges. The construction realizes that union for the same k prescribed scales at every n. The separated-block gluing in *SchurGapMantel.md* also gives one infinite B₃ integer sequence attaining the limiting avoidance proportion 1/r along some prefixes, since the lower count of already witnessed edges persists under all later extensions and the global upper bound applies to the entire infinite row.

## Countably many tests along a subsequence

Given any infinite source sequence and any countably many additive scale triples tested against the same B₃ target, there is an infinite source subsequence such that for each fixed test all pairs sufficiently far along that subsequence fail the test. Indeed every infinite induced subgraph of a triangle-free graph has an infinite independent set by the infinite Ramsey theorem. Apply it recursively, obtaining nested infinite sets avoiding the first j tests, and diagonally take one strictly later vertex from the j-th set each time. In particular for a single infinite integer B₃ row a subsequence can make every fixed finite rational palette sum-free on every sufficiently late pair when tested against the original full target, including sites that were never selected into the subsequence. The argument assigns no positive density to the subsequence.

The quantitative finite result also allows k to grow with n. For k≥2, at N=k(R_(k−1)(3)−1)+2 vertices some vertex has at least R_(k−1)(3) same-colour neighbors. Thus R_k(3)≤k(R_(k−1)(3)−1)+2. Together with R₁(3)=3 this gives R_k(3)−1≤k!Σ_(j=0)^k1/j!<e k!. Consequently if k!=o(n) then a uniform proportion at least 1/(e k!)−O(1/n) of all source pairs still avoid every test. The exact Ramsey–Turán formula above is sharper whenever the relevant Ramsey number is known.

These results concern pair occupancy in the full difference set; they leave the unconditional positive-liminf cubic-growth problem open. [SchurGapMantel.md](SchurGapMantel.md)
