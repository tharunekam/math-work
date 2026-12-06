# Common algebraic supports in the registered Hodge problem

Let (X) be the smooth projective variety in the registration. For a fixed degree (2k), a cycle (c) must be homologous inside (X) to a cycle on some algebraic subset (Y) of complex dimension at most (k). Two features of the registration need separate proofs. Its dimension bound is an existential hyperplane test, and its homology relation uses an explicit rational bounding chain in (X).

## A tuple of hyperplanes for a finite union

For a set (Y) given by homogeneous equations (P), choose a tuple (L) of (k+1) linear forms with no common projective zero on (Y). The affine zero locus of the ideal (I=(P,L)) is contained in the origin. The strong Nullstellensatz puts each coordinate variable into the radical of (I). Since the irrelevant ideal is finitely generated, some power of it is contained in (I).

Fix such an exponent (D). After projection to homogeneous degree (D), every degree-(D) monomial is a finite linear combination of the columns obtained by multiplying an equation or one of the linear forms by a homogeneous multiplier of complementary degree. The set of usable columns may be infinite. Only finitely many occur in the chosen representations of the finitely many monomials. Keep these multipliers and coefficients fixed while the tuple varies.

In the monomial coordinates, the resulting square matrix is the identity at (L). Each entry is affine linear in the entries of the tuple. Its determinant (p) therefore evaluates to one at (L). Wherever (p) is nonzero, the columns still span degree (D), so every coordinate power belongs to the specialized ideal. A nonzero vector on the support cannot annihilate every form in such a tuple. If the registered algebraic support is witnessed by another homogeneous representative, equality of their projectors gives a nonzero scalar multiple and preserves the simultaneous vanishing condition.

For finitely many supports, multiply their determinant polynomials. The product is nonzero over the complex numbers and has a nonvanishing evaluation with natural-number coordinates. This single tuple works for every component. The canonical algebraicity-of-union lemma then gives the original hyperplane definition of the same dimension bound for their union, including the empty union.

If (D_i) is the chosen exponent for component (i), there are \$m_i=\\binom{n+D_i}{D_i}\$ homogeneous monomials of that degree in (n+1) variables. Expanding the determinant bounds its total degree by (m_i). Thus any grid with more than \$\\sum_i m_i\$ distinct elements in each coordinate contains a simultaneous tuple. The finite grid lemma is in the worker sources. The specific determinant-degree estimate here is a mathematical bound; the supplied exponents depend on the equations and the original good tuples.

## What this gives in homology

For a fixed inclusion (Y\\subseteq X), a registered cycle (c) satisfies the original bounding-chain condition precisely when its class belongs to the image of rational singular homology from (Y) to (X). The comparison uses the face maps of the actual topological singular simplicial set, respects the alternating boundary, and sends the literal inclusion of chains to the homology inclusion. In extracting the bounding chain, the orientation is \$\\partial b=c-a\$.

Finite unions give upper bounds for any two admissible supports. Consequently the union of the associated images is a rational subspace. Finitely many classes in it can share one support, and this extends to any finitely generated subspace by taking generators. If a class lies outside it, a single rational functional on singular homology takes value one there and vanishes on the image of every admissible support.

The registered smooth chains that are supported in (X), are cycles, and have zero periods against all its off-diagonal test forms form a rational subspace at the chain level. Taking its image modulo boundaries preserves the existential choice of a representative. The remaining general Hodge assertion asks whether this image lies in the algebraic class subspace. This argument uses periods before passage to the quotient. It does not require individual periods to be defined on classes represented by arbitrary continuous chains.

## Verification

The sources, public declarations, pinned base, and checker are recorded in this worker directory. Only completed native receipts establish kernel acceptance. The exact root remains open.
