# A positive-defect single-star optimum above half density in Q₆₀

There is a spanning square-free graph G in Q₆₀ with 3·2⁵⁵ more edges than half the cube and with D=65·2⁵⁶>0. Every nontrivial feasible change confined to one star strictly worsens the lexicographic objective (E,−D). Here D counts empty coordinate squares minus squares with exactly two opposite edges. This disproves the proposed density-qualified sign lemma. It gives no counterexample to the asymptotic Erdős problem.

## Four shared coordinates

In Q₄ indexed by the usual four-bit integers z=0,…,15, use the two arrays

    M₀ = (0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0)
    M₁ = (1,3,1,2,0,0,3,2,2,3,0,0,2,1,3,1).

In graph Cₜ all four directions at z are present except Mₜ(z). Each displayed choice of an absent edge agrees at its two endpoints. Each coordinate square contains exactly one absent edge and M₀(z)≠M₁(z) at each vertex. These finite facts can be checked on 16 vertices and 24 faces. Thus Cₜ is 3-regular and square-free. Its star has a unique cardinality-maximizing choice. Indeed a missing direction conflicts with each of the three present ones, since their square has no other absent edge. No two present directions conflict.

For any center, two directions conflict when the two edges opposite the center in their coordinate square are both present. A replacement of the incident edges is feasible if and only if it contains no conflicting pair.

## The 56-dimensional facets

Write the underlying coordinates as (x,z), with 52 bits in x and four in z. Every facet uses the core Cₜ, independent of x.

In a dense facet, direction i of x is present if the parity of all bits of (x,z) except xᵢ is even. Two x-directions produce a square with one edge in each direction. A square with one x-direction and one core direction has exactly one x-edge, and its core edges have equal status. There are no full, empty, or opposite-only squares of either kind. The pure core faces all have three edges, so D=0. The mean degree is 3+52/2=29.

Write A for the set of the 52 directions present at a dense center and B for its complement. Directions in B conflict pairwise since flipping another x-bit reverses their status. Every direction in B conflicts with all three current core directions: the omitted x-direction is present at the neighbor in the core direction, and that core direction is present at the neighbor along x. Thus taking a member of B allows at most |A|+2 directions in all, namely the directions of A, the selected member of B and at most the one missing core direction. Without B the only way to attain the original |A|+3 directions is the original star.

For a sparse facet use the 13-group Q₅₂ construction from [the earlier proof](../erdos86-general-star/counterexamples.md). For completeness, label the groups by residues modulo 13, with four directions in each labeled by two bits. Give offsets 0,1,3,9 the labels 0,1,2,3. Every pair of distinct group indices lies in a unique translate of these four offsets, since the twelve signed differences are the nonzero residues. For i≠j let Aᵢⱼ be the label of i within the unique translate containing i,j, and Aᵢᵢ=0. Put Lᵢ(x)=⊕ Aᵢⱼ over groups j having odd bit parity in x. The only selected x-direction of group i is Lᵢ(x)⊕parity(z), using bitwise exclusive-or with 0 or 1.

At any fixed z and x, normalize labels by XOR with the current selection in their group. The normalized directions a in group i and b in group j conflict exactly when (a,b)=(Aᵢⱼ,Aⱼᵢ). This follows by flipping the other group bit before testing the two outer edges. Distinct siblings do not conflict. The four labeled directions in each translate form a clique, and the thirteen translates partition the directions. This gives a sharp upper bound of 13 on the number of x-directions in any feasible replacement. No square is full, since the normalized current zero labels never conflict. On an edge of the core the active x-label in every group shifts by 1, so the two horizontal edge sets are disjoint. No mixed square between x and z can be full. The sparse facet is 16-regular with all stars of maximum cardinality, since their x and z parts separately have bounds 13 and 3.

For a square-free graph on Qₙ with degrees d(v) the face identity is

    D = binom(n,2) 2^(n−2) − (n−1)E + Σᵥ binom(d(v),2).

Each square contributes one minus its edge count plus the number of adjacent edge pairs. Consequently D/2ⁿ=((n−2r)²−n)/8 in an r-regular graph. The sparse facet has D/2⁵⁶=65. At a regular graph every nontrivial size-preserving star change increases D by the number of removed edges, since the distinct neighbors at removed and added edges change from r to r−1 and r+1, respectively.

## Joining the facets and ruling out every improving star

Add four outer bits y. The facet at y=0 is sparse and the other 15 are dense. The core index for every facet is t=parity(y). In every new direction j retain the edge exactly when the parity of all (x,z,y)-bits except yⱼ is even.

An outer/horizontal square has exactly one outer edge. Its remaining edges are horizontal and parallel, so it is neither full, empty nor opposite-only. Each square in two outer directions has one edge in each direction. Therefore all contributions to D come from the original facets.

Fix a center. The currently omitted outer directions form a conflict clique, so a replacement can introduce at most one of them. Suppose it introduces j. Flipping any core bit makes this omitted outer edge present. Hence j conflicts with all three core directions present in the neighboring y-facet at the same z. The sole remaining core direction is currently present, because the two missing-direction tables disagree at z.

* At a sparse center this leaves at most 13 x-directions plus one core direction, two fewer than the old facet degree 16.
* At a dense center the old omitted x-directions are a clique. Every one conflicts with the sole allowed core direction because that direction is currently present. Thus at most |A|+1 horizontal directions can be selected, two fewer than the old |A|+3.

In both cases the single new outer edge cannot offset the loss of two horizontal edges. Every such replacement strictly loses total edges.

If no omitted outer edge enters, the horizontal star cannot gain cardinality inside its original facet. To tie the original total size, all current outer edges must remain and the horizontal replacement must tie the original horizontal cardinality. In a dense facet this forces identity. In a sparse facet all horizontal neighbors originally have horizontal degree 16; their outer degrees are also identical, since flipping any one horizontal bit reverses the statuses of *all* outer directions. Thus all horizontal neighbors of the center have the same total degree. Removing t old horizontal edges and adding t new ones, with t>0, increases the degree-binomial sum by exactly t at these neighbors and changes nothing at the center. This strictly increases D. These cases exhaust every replacement.

Each outer direction occurs at half its sites. The mean degree of G is

    (16+15·29)/16 + 4/2 = 483/16 = 30 + 3/16.

Therefore E=483·2⁵⁵, compared with half the cube's edge count 480·2⁵⁵. Also D=65·2⁵⁶ and D/2⁶⁰=65/16.

## Size of the obstruction in growing dimension

The same argument yields a family at exactly half density for which D/(n·2ⁿ) tends to 1/8. Let g=2ᵐ≥16. Replace the group indices by residues modulo g and the offsets by 0,1,4,6. Their twelve signed differences are ±1,…,±6, all distinct modulo g. For a group pair lying in no translate put both off-diagonal coefficients equal to 1. Each group still has four sibling directions; each translate is a four-clique and the g translates partition all 4g normalized directions. The additional group-pair conflicts can only decrease the maximum independent-set size, which is exactly g because the zero labels form a feasible star.

The sparse base in dimension 4g+4 is regular of degree g+3, hence has mean degree 1−g above half the dimension and D/2^(4g+4)=g(g−3)/2. The dense base has mean degree 1 above half the dimension and D=0. Use m outer checkerboard bits, one sparse facet and g−1 dense facets. The same two-edge horizontal loss for introducing an omitted outer edge proves strict single-star optimality. In dimension n=4g+4+m the mean degree is n/2 and D/2ⁿ=(g−3)/2. Thus a uniform upper bound D≤Cn·2ⁿ under the density assumption would require C≥1/8. This family does not decide whether a finite uniform C exists.
