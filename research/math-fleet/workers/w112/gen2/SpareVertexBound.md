# A quadratic spare-vertex bound for each fixed dimension

The [signed manifold construction](SpareVertices.md) allows the old ground subset \(W\) to be any set containing all vertices of old top faces. The following bound uses only the dimension \(n\ge2\) and the number \(f\ge1\) of those faces. It does not depend on how many lower-dimensional faces are present.

Put
\[
 t=\left\lfloor{\tfrac12 f\log_2(n+1)}\right\rfloor,\qquad b=f+t,\qquad
 L=\left\lfloor{\tfrac12\sqrt{b(b+nf+3)}}\right\rfloor.
\]
If at least \(1+t((n+1)L+1)\) original vertices occur in no old top face, the original has an integral same-vertex completion. In particular, for each fixed dimension the sufficient budget is quadratic in \(f\). Every acyclic \(n\)-complex extends to an integral \(n\)-tree after adjoining at most this many vertices, even if none were initially available. These sufficient bounds are deliberately explicit.

## Concentrating the arithmetic on a small group of rows

Choose old cone coordinates on \(W\) as in the geometric proof, with \(h=\binom{|W|-1}{n}\). The \(h\)-by-\(f\) old boundary matrix \(A\) has independent primitive columns. Its rows therefore generate \(\mathbb Z^f\). Every column has Euclidean norm at most \(\sqrt{n+1}\); it is the restriction to coordinate rows of a signed simplex boundary.

Choose any nonsingular square of \(f\) rows, with absolute determinant \(D\). Hadamard gives \(1\le D\le(n+1)^{f/2}\). While the selected rows span a proper subgroup of \(\mathbb Z^f\), some remaining row lies outside that subgroup. Adding it decreases the subgroup index by an integer factor of at least two. Hence a row set \(S\) generating \(\mathbb Z^f\) has \(f\le b'=|S|\le f+\lfloor\log_2 D\rfloor\le b\). The restricted columns in \(\mathbb Z^{S}\) form a primitive rank-\(f\) sublattice. It remains to choose \(b'-f\) complementary vectors there. The other \(h-b'\) standard coordinate units already correspond to actual old-ground cone simplices. None of these is an old top simplex, because its projected column would be zero in \(S\), contradicting the independence of the restricted columns. Inserting these simple cone simplices costs no private vertices. The full determinant on old coordinates is the restricted determinant times these diagonal units, even when the original columns have additional coefficients outside \(S\).

## Short completion vectors

Start with the primitive ordered columns in \(\mathbb Z^{b'}\). Suppose a proper primitive prefix \(P\) is already chosen. Select an ambient coordinate unit outside its real span. In the free quotient \(\mathbb Z^{b'}/\mathbb ZP\), divide its class by its content to obtain a primitive class. Choose an integral lift \(z\); the enlarged prefix is primitive. Orthogonal projection off the real span of \(P\) gives this \(z\) a projected length at most one, since the projected coordinate unit is divided by a positive integer. Reduce \(z\) by integer multiples of the earlier columns in reverse order, rounding its coefficients in their Gram–Schmidt directions to the nearest integers. Each remaining coefficient in these orthogonal directions has absolute value at most one half. The subtraction does not alter its quotient class.

At the \(j\)-th added vector, the original \(f\) orthogonalized columns had squared lengths at most \(n+1\), and the \(j-1\) later directions have squared lengths at most one. Therefore
\[
  \|z_j\|_2^2\le1+\tfrac14((n+1)f+j-1),\qquad
  \|z_j\|_1\le\tfrac12\sqrt{b'(b'+nf+3)}\le L
\]
in the second inequality using integrality of the one-norm for the final floor. Iterate to a full basis. These are computable operations on integer matrices; orthogonalization needs only rational scalar products.

Extend each \(z_j\) by zero outside \(S\) and read it as a signed sum of the old cone simplex boundaries. At most \(t\) such cycles need manifold sheets, each requiring at most \((n+1)L+1\) private vertices. Together with the final cone vertex this gives the displayed budget. The construction is on the original vertex set whenever that budget is available.

The [geometric replay](spare_sheet_construction.py) builds the punctured spheres and their signed collars from actual simplices. It also checks every internal ridge, the connected dual trees, the induced old boundary and the full signed square by exact fraction-free elimination in dimensions two, three and four. The square orders are 85, 187 and 335. These examples use two signed complementary vectors with old coordinates \((2,-1)\) and \((-3,2)\), deliberately exercising multiplicity and cancellation. [Exact physical results](spare_sheet_receipt.txt)

W01 previously studied coherent sheets, signed interfaces and spherical representatives in its particular Moore-space constructions. The explicit arbitrary-basis realization and uniform spare-vertex estimate here are paper results. The general same-ground assertion in the absence of available vertices remains open.
