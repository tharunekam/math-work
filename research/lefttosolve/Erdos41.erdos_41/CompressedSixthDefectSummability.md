# Hilbert–Schmidt compressions of the nonlinear sixth-moment defect

Let \(H=L^2[0,1]\) and let \(Z\) be any limiting Fourier field of ordinary integer \(B_3\) rows in the setting of [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md). Its second and mixed fourth moments agree with those of the proper complex Gaussian field \(G\) with covariance \(I\). Its squared cubic observables are bounded by their Gaussian counterparts, as a positive-operator inequality on \(\operatorname{Sym}^3 H\). Write \(B\) for the corresponding positive sixth-moment defect. For \(J_{g,h}f=f\odot g\odot h\), the positive compression satisfies
\[
 \|J_{g,h}^*B J_{g,h}\|_{\rm HS}\le C\|g\|_2^2\|h\|_2^2.                 \tag{1}
\]
The weights can be arbitrary square-integrable functions. This is a property of the full nonlinear field, with no assumption of independent coordinates. The full operator \(B\) itself has positive essential norm at bounded physical span.

## A bounded matrix of nonnegative defects

For fixed \(g\) and any orthonormal system \(u_i\), put \(m=\|g\|^2\), \(\gamma_i=|\langle g,u_i\rangle|^2\), \(W=|Z(g)|^2\), and \(S_i=|Z(u_i)|^2\). Define the real symmetric matrix
\[
 C_{ij}=\mathbb E|G(g)G(u_i)G(u_j)|^2-\mathbb E[W S_iS_j].
\]
Every entry is nonnegative by the cubic defect inequality. The exact fourth moments give \(\mathbb E W=m\), \(\mathbb E W S_i=m+\gamma_i\). The Gaussian sixth moment is \(m(1+\mathbf1_{i=j})+\gamma_i+\gamma_j+2\mathbf1_{i=j}\gamma_i\), by the six pairings, including coincidences. Hence
\[
 C_{ij}=(m+2\gamma_i)\mathbf1_{i=j}
            -\mathbb E[W(S_i-1)(S_j-1)].                               \tag{2}
\]
Subtracting a positive semidefinite Gram matrix gives \(a^\mathsf T C a\le\sum_i(m+2\gamma_i)a_i^2\) for real \(a\). Entrywise nonnegativity then bounds the absolute quadratic form on complex \(a\) by the quadratic form on its coordinatewise absolute values. Thus every finite section, and then the whole matrix on \(\ell^2\), satisfies
\[
 \|C\|_{2\to2}\le m+2\sup_i\gamma_i\le3m.                              \tag{3}
\]
If every \(u_i\) is orthogonal to \(g\), the sharper bound is \(m\). The matrix need not be positive semidefinite; this is why entrywise positivity is used separately.

## Positive and mixed compressions

Normalize \(h\ne0\) to a unit vector. Given any orthonormal family in \(h^\perp\), add \(h\) as one more member of the system in (3). Its column is precisely the sequence of diagonal quadratic forms \(\langle J_{g,h}^*B J_{g,h}u_i,u_i\rangle\), with an additional entry at \(h\). The column has squared norm at most \(9m^2\), independently of the family size. The positive compression to \(h^\perp\) is compact: an infinite-dimensional spectral subspace bounded below by a positive constant would violate this bound. Taking eigenvectors now proves that the compression to \(h^\perp\) has Hilbert–Schmidt norm at most \(3m\). Passing to the whole Hilbert space changes the zero-extended compression by rank at most two. Its operator norm is \(O(m)\), since \(0\le B\le6I\) and the symmetrization has norm one. Rescaling \(h\) proves (1).

For two different fixed pairs, \(J_2^* B J_1\) also belongs to the Hilbert–Schmidt class, bounded by a constant times the four weight norms. Indeed \(\|B^{1/2}J_i\|_{S_4}^2=\|J_i^* B J_i\|_{\rm HS}\), then apply the Schatten product inequality to \((B^{1/2}J_2)^*(B^{1/2}J_1)\).

## Sharp matrix bound on an explicit dependent system

In the finite vector space \(\mathbb F_2^d\), index a coordinate by each nonzero vector \(v\). Draw a uniform \(T\), let \(S_v=1-(-1)^{v\cdot T}\), and put \(Z_v=\sqrt{S_v}\,e(U_v)\) with independent uniform phases \(U_v\) independent of \(T\). These are generally dependent coordinates. Second moments and all proper Gaussian fourth moments hold by pairwise character orthogonality. The independent phases diagonalize cubic moments in the unordered triple monomials. The diagonal intensities are 4 for three identical indices, 2 for exactly two identical indices, and \(1-\mathbf1_{u+v+w=0}\) for three different indices. These are bounded by their Gaussian values 6, 2 and 1. Hence the full cubic positive-operator assumption holds.

Choose \(g\) to be a coordinate unit vector labeled \(w\). On the other coordinate vectors the matrix in (2) is the permutation \(u\mapsto u+w\), a disjoint union of transpositions. It has norm one, attaining (3) on \(g^\perp\), and its two-by-two blocks have a negative eigenvalue. In the model on the countable direct sum of binary vector spaces, the same construction uses independent fair bits for the character evaluation. The full defect has infinitely many orthogonal cubic monomials with positive deficit, while every fixed-pair compression obeys (1). The example attains the constant under the two moment assumptions used in (2)–(3). A genuine finite-row escape has an additional complete positivity property. For (u+v=w) the binary example fails it, as the mixed deficit is one and both matching diagonal entries in the same link are zero. The three-coordinate separation is proved in [FiniteAngularEscapeCone.md](FiniteAngularEscapeCone.md).

## What is already forced for the physical principal contribution

For physical rank quantile \(Q\), let \(Ef(\xi)=\int f(t)e(\xi Q(t))dt\). The principal lower operator \(P_{g,h}\) has quadratic form \(\int |Ef|^2|Eg|^2|Eh|^2\) and is dominated by the compression in (1). Its Hilbert–Schmidt property also has a separate direct arithmetic proof. In a finite integer \(B_3\) row, noncanceling signed labels \(a+b-c\), with \(c\ne a,b\), have at most two ordered presentations. Indeed, comparison of two such labels forces the negative sites to agree by ordinary triple uniqueness, then recovers the positive pair. Canceling triples contribute only \(O(n^2)\) records. After division of the physical sites by \(n^3\) and normalization by \(n^3\), the limiting signed triple measure thus has density at most 2. This argument allows \(a=b\).

For an arbitrary Hilbert–Schmidt kernel \(K(t,s)\), disintegrate the weighted measure \(g(u)K(t,s)\,du\,dt\,ds\) over \(Q(u)+Q(t)-Q(s)\). Conditional Cauchy–Schwarz and Plancherel give
\[
 \int |Eg(\xi)|^2\left|\iint K(t,s)e(\xi(Q(t)-Q(s)))\,dt\,ds\right|^2d\xi
 \le2\|g\|^2\|K\|_{\rm HS}^2.
\]
Taking \(K=\sum_i a_i u_i\otimes\overline{u_i}\) for orthonormal \(u_i\), and applying Cauchy–Schwarz against \(|Eh|^2\) in the measure \(|Eg|^2d\xi\), controls the square sum of all positive diagonal values of \(P_{g,h}\). Here \(\int |Eg|^2|Eh|^4\le6\|g\|^2\|h\|^4\) is the usual positive principal cubic estimate. This separates the purely arithmetic bound on the principal contribution from (1), which controls all escaped sixth mass together.

A bounded-cubic counterexample would have to satisfy the operator inequalities above at every physical tangent, including cross pairs of rank directions. The estimates alone leave the arbitrary cubic budget open.
