# Six-hole near-equality type zero

The one-exception family with underlying outsider edge graph K1,3 plus three disjoint edges is excluded. This is near_equality_index zero in tree 22f7c1e4691e876631e12ccc68e53a2ecf48a741. It has six holes, one vertex of signed degree 39 and twelve of degree 37. Its canonical signatures are [7,1,2,4,8,8,9,16,16,18,32,32,36].

The earlier near-equality proof fixes every pair incident to a tight vertex by c−2h=5+sigma_other. The independent pair propagator combines these exact values with signed degree sums and the induced ordinary caps, including E−2H≤66,90,120 at orders ten, eleven and twelve. The latter follow from tree 7d57bcceadc923cc58433c6cb705ba6907099ec2.

The selected certificate requires only rows of size at most seven, the established eight-row exclusion. The stronger size-six theorem and subsequent normalization are unnecessary here. A direct labelled enumeration forms 13,493 allowed row masks. Averaging under the actual marked automorphism group gives 880 row variables. The other 51 variables in the discovery model have zero coefficients in the certificate.

There are 38 selected inequalities. They consist of vertex normalization, incident fork bounds, pair fork bounds, no-opposite restrictions, triple capacity, induced ordinary caps, source counts and one arc lower bound on a hole-free subset. For that last row, mask 3518 contains no designated hole. Its blank pairs form a pseudoforest, giving at most one blank per vertex and hence at least C(k,2)−k internal arcs. This uses the previously established blank pseudoforest bound at computations/uniform-fourteen/blank-pseudoforest.md.

The independent coefficient generator constructs actual permutations of the thirteen labelled vertices and takes row orbits by union-find. It reconstructs every selected coefficient and right-hand side from the corresponding labelled inequality. For the combined row over 931 variables in the unit interval, the sum of its negative coefficients is −1,096, strictly above its required upper bound −341,128. The exact integer gap is 340,032.

Run node replay.js to rebuild pair intervals and every coefficient, then replay the BigInt contradiction. No numerical solver is required. The recorded checks ran in V8. Native Node and Lean kernel replay remain pending.
