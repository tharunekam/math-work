# The opposite-sign quartic and a 42-site rational-angle threshold

In a general-position [doubled-angle redrawing](odd_angle_doubling.md), n≥42 forces a monochromatic seven-clique and puts the original sites on a circle together with possibly its center. The [rational-angle descent](rational_angle_924.md) and [Fu circle bound](rational_angle_circles.md) give this same structural conclusion at n≥42 for any general-position rational-angle set, and the global half-distance inequality follows. For totally positive unit squared-distance palettes the indefinite branch from the [unit criterion](cm_unit_directions.md) already supplies the distinct distances, so the same threshold gives the half bound there as well.

Normalize a monochromatic circle clique so that its sites are unit points a and its partners are a². For any other site z with partner w use the opposite-sign quartic F of [the earlier proof](odd_angle_doubling.md). Writing U=w+z², V=w conj(z)+z and T=Im(w conj(z)²), one has

    F(X)=U−2V X+2iT X²+2conj(V) X³−conj(U) X⁴,
    T=Im(V conj(z)).

These identities follow by expansion. A clique member joined to z in the opposite sign gives a root of F. If z has an edge of the clique's own sign to even one of its members b, then F is not identically zero: substituting b tests the opposite sign, which fails for that nonzero source and target edge.

Fix four distinct anchor sites from this clique and consider all sites z outside them inducing the opposite sign to all four and the clique's own sign to at least one other clique member. Their nonzero quartics have degree four and identical four distinct roots, so they are scalar multiples of one polynomial F₀ arising from any such site. Each constant U is nonzero (the leading coefficient is −conj(U)); the relation between the leading and constant coefficients implies these scalars are real. If V₀=0 then T₀=0 by the second identity. All four roots would then satisfy X⁴=U₀/conj(U₀), giving antipodal pairs, impossible in a monochromatic clique. Hence V₀≠0. Real proportionality and the second identity place every such z on the fixed line

    Im(V₀ conj(z))=T₀.

There are at most two such sites by original general position.

Now suppose no monochromatic seven-clique exists. For an edge ab, call its sign red and let S be its common red neighbors. By [the induced five-site argument](odd_angle_54.md), red adjacency on S gives disjoint clique components, each of size at most four; there are at most three components unless all are singletons. If some component S₀ has size four, then S₀ together with a,b forms a six-clique. Each member of S outside S₀ has the opposite sign to all four specified anchors of S₀ and the original sign to a,b. The new four-anchor line bound thus gives |S|≤4+2=6. If every component has size at most three then |S|≤9, also allowing the all-singleton case |S|≤6. Every edge therefore belongs to at most nine monochromatic triangles.

The same triangle counts as before now give n(n−1)(n−5)/24≤T≤9 binom(n,2)/3, implying n≤41. This proves the announced threshold. The argument retains an intermediate interval from eighteen through forty-one and requires a doubled-angle redrawing or its stated arithmetic/geometric consequences.
