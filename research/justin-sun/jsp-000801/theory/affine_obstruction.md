# An odd obstruction to one-point affine deletion

The seven positive odd numbers 1, 3, 5, 9, 15, 27, 49 have pairwise distinct equal-cardinality subset sums. Their 35 three-element sums are distinct. The other levels are checked by the accompanying verifier, or by complementation and padding equal-length pairs to triples. Nevertheless their ordinary dissociation dimension is five. The four relations

    1+3+5 = 9,
    1+5+9 = 15,
    3+9+15 = 27,
    1+49 = 3+5+15+27

have empty common support intersection. Thus after deleting any one point there is still a relation on the surviving six. The verifier supplies a dissociated five-subset.

There is a structural reason the last, two-versus-four, relation matters. In an affinely dissociated positive set, fix m≥2. Among all identities in which a single element equals a sum of m distinct other elements, the smallest singleton occurring as a sum belongs to every such identity. In fact two different such identities have the same coefficient sum m−1. Subtract their signed relation vectors. If there is no coordinate at which they have opposite signs, the result is a nonzero balanced ternary relation, contrary to affine dissociation. At least one singleton on the two right sides must therefore occur as a summand on the other left side. Positivity forces it to be the smaller right side. Equal right sides in distinct identities are ruled out because their subtraction is already a nonzero balanced ternary relation. The claimed common point follows.

This permits one deletion to kill all relations of a fixed singleton type. In the example all three three-versus-one identities pass through 9. The two-versus-four identity avoids 9, so the deletion does not establish ordinary dissociation. Neither this obstruction nor the structural lemma decides the strong odd cardinality bound.
