# Any fourteen point translations generate the full alternating group

Let \(A\) be any fourteen points of a hypothetical 133-point Steiner geometry with thirteen-point plane closures. Then
\[
                         \langle L_a:a\in A\rangle=A_{133}.
\]
Thirteen is insufficient since a whole plane preserves itself. In particular any permutation commuting with these fourteen translations is the identity, and every invariant partition of the points is trivial.

The [sharp transitivity theorem](sharp-fourteen-translations.md) gives transitivity. The [line case](fourteen-line-translations.md) already gives the full alternating group when \(A\) contains a line. Assume \(A\) is a cap.

## An invariant partition

Three noncollinear centers act transitively on their own thirteen-point plane \(P\). Indeed their translations preserve \(P\). An intransitive action there would have a nonempty proper invariant even subset. The [finite plane calculation](point-translation-transitivity.md) allows three centers for such a subset only if they are collinear. This also shows that the order of the generated group \(G\) is divisible by thirteen.

Suppose \(G\) preserves a nontrivial partition into blocks of imprimitivity. Their size is seven or nineteen since \(133=7\cdot19\). For any three centers, their subgroup acts transitively on \(P\) and permutes the intersections with the blocks. These intersections have a common size dividing thirteen. If there are seven blocks then the whole plane lies in one block. Every three centers would then lie in one block, so all centers lie in a single block, preserved by every generator since it contains its fixed point. This contradicts transitivity.

If there are nineteen blocks of size seven, every center-generated \(P\) meets thirteen distinct blocks in one point each. Thus all fourteen centers lie in different blocks. Refer to their blocks as their labels. Fix distinct \(a,b\in A\). Their two quotient permutations have a fixed common three-label orbit, from the physical line through \(a,b\). On the other ten labels used by a plane \(P\) containing \(a,b\) and a third center, the two permutations have either a single orbit of size ten or two orbits of sizes four and six. These are their actual respective orbits in the full nineteen-label permutation action because \(P\)'s support is invariant and the projection on \(P\) is a bijection.

If a ten-orbit occurs, any plane generated using another third center must use exactly that same set of ten noncentral labels: there are just six other labels outside it and the three-label orbit. All fourteen center labels would lie in one thirteen-set. Therefore **every center pair in every center-generated plane is of the split four-plus-six type**.

In either STS(13), place an edge on a pair precisely when the corresponding two involutions have this split action outside their physical line. Neither resulting graph contains a four-clique. In the cyclic model there are 39 edges and 26 triangles, and in the other model 24 edges and two triangles. The [checker](sharp-fourteen-alternating.cjs) constructs the two graphs from the actual point multiplication, inspects all subsets and reports the [counts](sharp-fourteen-alternating.json). In particular every center-generated physical plane contains just three centers.

The twelve choices of a third center now give twelve distinct physical planes on the line \(ab\). After removing its three labels, the sixteen remaining labels cannot contain two separate four-orbits *and* two separate six-orbits, which would use twenty labels. Thus all twelve projected supports share one fixed noncentral orbit, of size four or six. Take one of its labels. Its physical block meets all twelve planes at points outside the line \(ab\). These twelve points are distinct because two planes on \(ab\) intersect exactly in that line, whereas the block has only seven points. This contradiction proves primitivity.

## Identifying the primitive group

The classification of primitive permutation groups of degree below 2500 is due to [C. M. Roney-Dougal](https://research-portal.st-andrews.ac.uk/en/publications/the-primitive-permutation-groups-of-degree-less-than-2500/). The [immutable degree-133 entry of the GAP primitive-group library](https://github.com/gap-packages/primgrp/blob/4ce779157c2a89b2ef513caf1efb2afb905baf2b/data/gps1.g#L1525-L1529) lists precisely \(\mathrm{PSL}(3,11)\), \(A_{133}\) and \(S_{133}\). The independently maintained [Magma handbook](https://docs.magma-maths.org/FiniteGroups/DatabasesOfGroups/primgp-data.html) describes the same classification range.

The projective group has order \(11^3(11^3-1)(11^2-1)=212427600\), congruent to eight modulo thirteen; the scalar-center divisor is \(\gcd(3,10)=1\). This excludes it by the plane orbit above. Every \(L_a\) consists of its fixed point and 66 transpositions, so \(G\) lies in \(A_{133}\). The remaining primitive group is \(A_{133}\) itself. This conclusion is conditional on the existence of the geometry.
