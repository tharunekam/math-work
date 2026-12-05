# Four contacts is the exact maximum on a unit circle over the totally real integers

Let R be the ring of all totally real algebraic integers in a fixed real algebraic closure. Every real unit circle meets R² in at most four points. The circle centered at the origin reaches this bound at (±1,0) and (0,±1).

Take any finite collection of at least three such contacts and put their coordinates in one totally real number field K. The center c is in K² by the nonsingular circumcenter formula. Identify the plane with C and let a_j be the unit complex radial vector at contact j, so conjugation gives a_j⁻¹. All a_j lie in L=K(i). They need not individually be algebraic integers. By the chord classification in totally-real-integer-global.md, every ratio a_j/a_k is a root of unity. If the chord is non-axis (both its real coordinate differences are nonzero), the relative order belongs to {2,3,4,5}. An axial chord from a pin v can only go to v⁻¹ or −v⁻¹: relative to the center these reflect v across the horizontal and vertical axes. Some of these candidates can coincide with the pin; we only use an upper bound.

## At most two classes after removing the 2-primary roots

Write μ₂∞ for roots of unity of 2-power order, including 1, and group the radial vectors by the equivalence relation a∼b if a/b∈μ₂∞. If there is just one class, continue to the next section. Otherwise fix a prime ideal P of O_L over 2. Reduction modulo P kills all 2-power roots of unity, and is injective on odd-order roots of unity. For the latter, an odd-order nonidentity root ξ reducing to 1 would satisfy 1+ξ+⋯+ξ^{m−1}=0 for its odd order m, which reduces to 1=0. Thus two arbitrary roots of unity have the same reduction exactly when their quotient has 2-power order.

Choose a_j and a_k in different classes. Both the chord a_j−a_k and its conjugate a_j⁻¹−a_k⁻¹ are algebraic integers, being differences of contact coordinates in R+iR. The factors 1−a_j/a_k and 1−a_k/a_j are P-units. Factoring the two differences gives nonnegative P-valuations for both a_k and a_k⁻¹. Hence a_k is a P-unit, as is every a_l because their ratios are roots of unity. We may now reduce the a_l without making any assumption of global integrality.

For all l,h, the expression (a_l+a_l⁻¹)−(a_h+a_h⁻¹) is twice the difference of the real coordinates of the contacts, hence vanishes modulo P. Thus every reduced radial vector t satisfies the same quadratic equation t²−bt+1=0 in the residue field. At most two distinct reductions occur. Among P-unit radial vectors, equality of reductions is equivalent to equality of reductions of their torsion ratio with 1. The preceding characterization gives at most two classes.

## A single class has at most four contacts

Partition this class further using the subgroup μ₄ of fourth roots. Between two different μ₄ classes all chords must be axial: their relative order is a power of two exceeding 4, which the non-axis classification excludes. If there were three such classes, one contact from each would give three pairwise axial chords. A noncollinear triple cannot have that property, and three distinct points of a circle are noncollinear. If there are two classes then any fixed point in one can have at most two axial contacts in the other, so each has size at most two. If there is only one μ₄ class it has size at most four.

## Two classes together have at most four contacts

From any fixed pin v in either class, there is at most one non-axis partner u in the other class. Indeed the relative root u/v has a fixed nontrivial odd part as u varies in that class, while the possible orders of a non-axis cross-class chord are 3 and 5. Each such root must therefore equal its odd part. Together with the two axial candidates, each class has at most three points.

If there were five or more points, one class A would have exactly three members, and the other would contain two distinct pins v and w. For each of v and w, both its axial candidates must be in A; otherwise at most two of A's three points could be its partners. Thus A contains both {v⁻¹,−v⁻¹} and {w⁻¹,−w⁻¹}. When w≠−v these pairs are disjoint, impossible inside a three-element set. When w=−v the pairs coincide; writing u for the remaining member of A, both ratios u/v and u/w must be non-axis roots of odd order. Since they are negatives of each other, one has even order. This contradiction proves the cap.

Consequently a rich circle in this arithmetic setting contributes at most four unordered triples or 24 ordered triples. This finite contact cap applies independently of the count of rich circles or the degrees and heights of the coordinates.
