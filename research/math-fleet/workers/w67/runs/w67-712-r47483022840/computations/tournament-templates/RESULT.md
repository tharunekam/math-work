# A 5/9 upper bound for tournament templates of arbitrary size

Give each unordered pair of distinct colors exactly one direction. Include the repeated type iij precisely when i points to j. Among distinct triples, the only possible tetrahedron-free types are directed cycles. Indeed a vertex with two outgoing arcs would, when doubled, complete a tetrahedron. Including all directed cycles still gives a legal template, since every four-vertex tournament has a transitive triple. It suffices to bound this maximal template.

Put nonnegative masses xᵢ on the colors, with total 1, and let bᵢ be the total mass of the outneighbors of i. Write D for the total mass of all allowed ordered triples. Then

    D = 1 − Σᵢ xᵢ³ − 3 Σᵢ xᵢ bᵢ².

To see this, sample three colors independently. The triple fails exactly when all three colors coincide or one of the three positions points to both other positions. These four events are disjoint. This statement also covers a word with exactly two equal colors. The single color is a forbidden top precisely when it defeats the repeated color. Independence gives the displayed identity. We also have 2 Σᵢ xᵢ bᵢ = 1 − Σᵢ xᵢ² because each pair of distinct colors contributes once.

## Diffuse weights

Completing squares in the two identities gives

    5/9 − D = Σᵢ xᵢ (xᵢ−1/3)² + 3 Σᵢ xᵢ (bᵢ−1/3)² + (1/3 − Σᵢ xᵢ²)/3.

Whenever the largest weight is at most 1/3, the last term is nonnegative because Σᵢ xᵢ² ≤ (max xᵢ) Σᵢ xᵢ. Equality forces every positive xᵢ and its outneighbor mass to equal 1/3. These conditions give exactly a directed three-cycle with equal masses on its three colors.

## A bound at a heavy color for every tetrahedron-free template

For any fixed template its cubic attains a maximum on the finite simplex. Let a be a positive weight at a maximizing vector. Let Tᵢ be the probability of an allowed triple given that its first color is i, and b the mass of colors j for which iij is allowed. Put c=1−a−b. The derivative along (1−t)x+t eᵢ at zero is 3(Tᵢ−D). For all sufficiently small positive and negative t the vector is still in the simplex, so Tᵢ=D. This includes a=1, where the segment is constant and D=Tᵢ=0.

In the two remaining positions a single further copy of i can contribute at most 2ab. Two colors both drawn from its outneighbors cannot contribute. Two distinct outneighbors would yield a tetrahedron after doubling i. A repeated outneighbor would require jji in addition to iij, giving a tetrahedron of type iijj. The other draws contribute at most c²+2bc. Therefore

    D ≤ 2ab+c²+2bc = a²+(1−a)²−(b−a)².

For 1/3 ≤ a ≤ 1/2, the right hand side is at most 5/9, with equality requiring a=1/3. For a ≥ 1/2, the quadratic is maximized on 0 ≤ b ≤ 1−a at b=1−a, giving at most 2a(1−a) ≤ 1/2. This argument applies to every legal template, including ones with unoriented color pairs.

At a globally maximizing weight vector for a tournament template the diffuse calculation or the heavy-color bound applies. Hence the supremum over every number of colors is 5/9. Its only positive support at equality is a uniformly weighted directed three-cycle. A proper subtemplate can reach equality only if it contains all four required types on that support. For general templates this argument shows that exceeding 5/9 requires every color to have weight strictly below 1/3 at every maximizer exceeding that threshold. The case of unrestricted partial orientations remains open.

## Relation to prior work

Uniformly orienting the pairs of parts gives a complete multipartite oriented blowup with no induced directed four-cycle. Its Fon-der-Flaass hypergraph is the complement of the tournament template used above. Razborov proved a 4/9 asymptotic lower bound for the Fon-der-Flaass hypergraph when the underlying graph is complete multipartite, allowing more general orientations between the parts. The argument above gives a direct finite weighted proof for the uniform orientations and an equality classification in that subclass. [Razborov, 2010](https://arxiv.org/abs/1008.4707)
