# The ternary point–host incidence code

For any regular host system described in [CAP-SECTIONS.md](../CAP-SECTIONS.md), every projective point belongs to \(1\bmod 3\) of the 109 vector host planes. Write \(u_P\in\mathbb F_3^{1093}\) for the point indicator of a projective plane \(P\subset PG(6,3)\). The condition on the host set is
\[
  \sum_{P\ {\rm selected}}u_P=\mathbf 1.
\]
The matrix of all candidate plane indicators has **rank 904**. Fixing the cardinality takes care of its constant coordinate. The remaining **903** coordinates are independent linear constraints on the host coefficients in the unrestricted plane universe. The **357** disjoint-solid constraints [previously calculated](HOST-PLUCKER.md) detect its highest-degree part; the other **546** coordinates measure lower-degree information.

Point–flat rank over the defining characteristic is classical. The 904 is a specialization of Hamada’s rank formula; the argument below gives an elementary proof for this parameter and identifies the precise quotient tested by disjoint solids. [Hamada’s formula, Result 5.51](https://cecas.clemson.edu/~keyj/Key/chapterAp.pdf#page=79) · [Survey of projective geometry code dimensions](https://www.sciencedirect.com/science/article/pii/0012365X9290538Q)

## Reduced polynomials

Every function on the vector space \(\mathbb F_3^7\) has a unique polynomial with individual exponents in \(\{0,1,2\}\). This follows by evaluating the one-variable basis \(1,x,x^2\) at the three field elements, then taking seven tensor products. A projective plane is a vector three-space \(P\) with codimension four. If its annihilator has basis \(\ell_1,\ldots,\ell_4\), its vector-space indicator is
\[
  f_P(x)=\prod_{i=1}^4(1-\ell_i(x)^2).
\]
It is even under replacing \(x\) with \(-x\), and reducing by \(x_i^3=x_i\) leaves only even degrees at most eight.

Conversely, every subspace indicator of codimension at most four is in the span of these plane indicators. For a vector \(m\)-space \(Y\) with \(m\ge3\), sum the indicators of every three-space in \(Y\). At each nonzero \(x\in Y\) the number of summands containing \(x\) is the Gaussian coefficient \({m-1\brack 2}_3\equiv1\bmod3\); at zero it is \({m\brack3}_3\equiv1\bmod3\). At points outside \(Y\) the sum vanishes. The congruences follow directly from the product formula for Gaussian coefficients.

Every product \(\prod_{i=1}^j \ell_i^2\), \(j\le4\), expands into a signed sum of indicators of common kernels of at most four forms, using \(\ell^2=1-\mathbf{1}_{\ker\ell}\). Every quadratic monomial is a linear combination of squares of linear forms by polarization in odd characteristic. Factoring any even monomial of total degree at most eight into at most four quadratic monomials now proves the reverse inclusion.

The counts of reduced monomials of degrees \(0,2,4,6,8\), respectively, are the corresponding coefficients of \((1+t+t^2)^7\):
\[
  1,\quad 28,\quad 161,\quad 357,\quad 357.
\]
Restriction to the 1,093 projective points preserves independence. A nonzero difference supported only at the origin would be a nonzero multiple of \(\prod_i(1-x_i^2)\), whose unique reduced polynomial has degree fourteen. This proves the claimed rank. All host indicators have value 1 at zero; the constant coordinate of their sum therefore counts the selected planes modulo three.

## Exactly what the complementary solids measure

For a vector four-space \(X\), the sum \(\sum_{x\in\mathbb F_3^7} f_P(x) f_X(x)\) is \(|P\cap X|\) in \(\mathbb F_3\). It is one when the projective plane and solid are disjoint and zero otherwise. The same polynomial argument shows that indicators of the codimension-three spaces span all reduced even polynomials of degree at most six.

For a nonconstant positive exponent \(j\), the sum of \(x^j\) over \(x\in\mathbb F_3\) vanishes if \(j\) is odd and equals \(-1\) if \(j\) is even; for \(j=0\), the sum of the three ones is zero. Thus the pairing of monomials of degrees at most eight and six can be nonzero only when their exponent vectors add to \((2,2,\ldots,2)\). Their total degrees must be exactly eight and six. The pairing on these top layers is a nonzero scalar times a permutation matrix. Its rank is precisely 357. For a constant target, all these pairings vanish since a four-space contains \(3^4\) vectors. The other 546 nonconstant degrees supply separate linear constraints.

## Finite test for a partially selected host system

Let \(F\) be a forced set of distinct planes and \(A\) an exhaustive superset of all remaining allowed hosts. A necessary condition for completion is
\[
 \mathbf1-\sum_{P\in F}u_P\ \in\ {\rm span}_{\mathbb F_3}\{u_P:P\in A\}.
\]
A separating row \(w\) proves impossibility when it vanishes on every allowed column and has nonzero pairing with the displayed defect. This relaxes the coefficients of the remaining planes from zero–one to arbitrary ternary values. Passing that test consequently leaves existence undecided. An application must include all possible host planes, including those containing none of the already visible line supports.

An independent calculation constructs 904 independent actual plane indicators in 906 deterministic draws. The same implementation constructs 357 independent disjointness tests using actual solids and their intersections with those 904 plane witnesses. The rank lower bounds involve exclusively explicit projective subspaces and ordinary ternary row reduction. The polynomial proof supplies matching upper bounds. [Reproduction](verify-host-incidence.py) · [Numerical receipt](host-incidence-receipt.json)
