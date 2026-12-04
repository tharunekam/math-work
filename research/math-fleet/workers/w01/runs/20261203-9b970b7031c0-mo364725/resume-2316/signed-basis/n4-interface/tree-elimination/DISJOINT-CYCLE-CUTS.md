# A degree-three cut with disjoint cycle supports passes

Let E=∂₃ and Q=∂₄ of a finite simplicial pair satisfy ker_Z E=im_Z Q and have im_Z E primitive in the triangle coordinates. For any two primes p and q and any red/blue coloring of the tetrahedron columns, the p-red, q-blue matroid intersection cut passes if the p-cycle space ker_p(E_R) has a basis with pairwise disjoint supports. The conclusion also holds when the q-cycle space of the blue side has this property. In particular a failed cut would require overlapping distinct minimal p-cycles among the red tetrahedra and overlapping distinct minimal q-cycles among the blue tetrahedra. Both claims include relative pairs with discarded triangle rows.

## Red cycles and the blue rank deficit

Primitivity of the image of E and the integral exactness imply ker_s E=im_s Q in every prime field, by tensoring the split short exact sequences of free lattices. The rank of E in every field equals its rational rank r. Write Q_R for the matrix of the *whole* upper boundary restricted to the red tetrahedron rows. If there are n_R red columns, then
\[
 \operatorname{rank}_q Q_R=n_R-r+\operatorname{rank}_q E_B.
\]
Indeed this is the dimension of the projection to R of the whole q-kernel of E, whose projection kernel is the q-kernel supported on B. Thus the cut condition rank_p E_R+rank_q E_B≥r is equivalent to
\[
 \operatorname{rank}_q Q_R\ge b,\qquad b=\dim\ker_p E_R.
\]

Take the supports S₁,...,S_b of a disjointly supported p-cycle basis. On any support carrying some nonzero integral E-relation, take a primitive such relation. It reduces to a nonzero q-cycle, by primitivity of its coordinates. It may have smaller support after reduction, but different chosen vectors still have disjoint supports. Extend each by zero to the other tetrahedra. By exactness its red projection belongs to im_q Q_R. Call these the first type of supports.

On any remaining support S_i the indicated columns of E are rationally independent. Their p-cycle forces every nonsingular square on all these columns to have determinant divisible by p. Genuine simplex-boundary minors through order four all have magnitude at most one, as proved in theory/POSITIVE-CASES.md and reviewed in the order-nine packet. Thus |S_i|≥5. Each tetrahedron node on S_i occurs in some genuine Q column, since its p-cycle lies in im_p Q. Its row remains nonzero over q because its entries are signed units or zero.

Let U be the union of these second-type supports. Some column basis of Q_R restricted to U over q covers every row of U: if a row vanished on the basis it would vanish on the whole matrix. Each of those columns has at most five tetrahedron facets. It follows that the rank on U is at least |U|/5, in turn at least the number of second-type supports. The independent q-reductions from the first type lie in the kernel of the projection from im_q Q_R onto U, since their supports avoid U. Adding the two dimension bounds yields rank_q Q_R≥b. The same proof with the colors and fields exchanged gives the other condition.

When every retained triangle is incident with at most two red tetrahedra, the p-cycle space has such a basis. Each row with a single nonzero forces one variable to zero; a row with two relates its two variables by a sign. On each connected component of the edge graph these equations leave at most one free parameter with all component coordinates equal up to sign. Possible sign inconsistency over an odd field or an anchored variable makes the component's dimension zero. Choosing one generator per surviving component gives the required disjoint supports. Thus a failed cut requires at least one retained triangle incident with three or more red tetrahedra and at least one incident with three or more blue tetrahedra, possibly different triangles. More generally if all minimal field-cycle supports are pairwise disjoint they themselves carry such a basis, since elementary cancellation decomposes every cycle into minimal ones. This proves the assertion about overlapping minimal cycles.

This criterion recognizes whole cuts and can discard them regardless of their vertex count or the sizes of their signed minority trees. It does not prove that all cuts of an arbitrary degree-three exact pair pass.
