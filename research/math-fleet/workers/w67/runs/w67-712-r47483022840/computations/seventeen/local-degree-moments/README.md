# Ordinary triple bounds from local outgoing degrees

On a subset of a tetrahedron-free template write e for its ordinary count, and n_j for its number of vertices with j destinations within the subset. Ordinary triples cannot be forks and each pair supports at most one oriented arc. All the following upper bounds have equality examples.

|Order|Upper bounds|
|--|--|
|4|e+2n₃≤3|
|5|e+n₃+4n₄≤7 and e+2n₃+5n₄≤8|
|6|e+n₃+3n₄+7n₅≤14, e+n₃+4n₄+8n₅≤15, and e+2n₃+5n₄+9n₅≤17|

A four-point star excludes three ordinary triples, which proves the first bound. Summing it over the five deletions gives 2(e+n₃+4n₄)≤15, hence the first five-point bound. For the second, let q count points having at least two destinations and H count holes. When q≥2 one has H+q≥2. If q=1 the four other vertices have no fork and include a hole. At q=0 there are at most seven ordinary triples and at least three holes. Expanding H+q≥2 proves the claim.

For any k-point bound e+Σ a_j n_j≤b, double counting k-subsets within n vertices gives

choose(n−3,k−3)E + Σ_v Σ_j a_j choose(d_v,j) choose(n−1−d_v,k−1−j) ≤ b choose(n,k).

Every ordinary edge has choose(n−3,k−3) extensions. If vertex v has d_v full destinations, the two factors count k-subsets in which it has exactly j. The transfer also applies to fixed intersection sizes with a vertex partition through products of binomial coefficients.

Run `node verify.js`. All maximizers' counts by degree histogram are checked by independent exhaustive methods. The first uses three states per pair and downward subset dynamic programming. The second enumerates mutually compatible outgoing rows and removes one edge of a surviving tetrahedron recursively. Both methods establish exactly the same tables of shape maxima on 4, 5 and 6 vertices. In all, there are 19,64,223 feasible degree histograms from 729,59049,14348907 labelled orientations. The final inequality in each array of tables.json is the ordinary-plus-fork universal bound. The finite certificate and transfer do not by themselves settle the seventeen-point endpoint.
