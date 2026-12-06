# Exact marked-gap formula for the natural cofactors

Let \(P=\operatorname{per}D,\ D_{ij}=|i-j|\), and \(F_d=\sum_{i<n-d}\operatorname{per}D_{\widehat i,\widehat{i+d}}\). For \(S=\{x_1<\cdots <x_k\}\), \(k\ge2\), put
\[
 q(S)=2^{k-2}(x_k-x_1)\prod_{j<k}(x_{j+1}-x_j).
\]
If \(\mathcal P\) is a partition of the \(n\) sites having no singleton blocks and \(b=|\mathcal P|\), give it weight \(b!\prod_{S\in\mathcal P}q(S)\). These weights sum to \(P\). For each block count its \(k-1\) consecutive gaps and also its full span. Count both copies if the block has size two. Under the normalized partition law,
\[
             \frac{2d F_d}{P}
      =\mathbb E\sum_{S\in\mathcal P}
            \left(\#\{i:x_{i+1}-x_i=d\}+{\bf1}_{x_k-x_1=d}\right).
\]

Here is a direct verification. The determinant of the distance matrix of this weighted path is \((-1)^{k-1}q(S)\), and its inverse is
\[
      -\tfrac12 L+\frac{(e_1+e_k)(e_1+e_k)^{\mathsf T}}{2(x_k-x_1)},
\]
where the path Laplacian \(L\) takes conductances \(1/(x_{j+1}-x_j)\). These are the weighted tree distance determinant and inverse formulas of Bapat, Kirkland and Neumann, *On distance matrices and Laplacians* (2005), DOI 10.1016/j.laa.2004.05.011. For the determinant formulas on a path one can alternatively subtract each preceding row and preceding column from the next, working from the last row and column toward the first. This yields a diagonal block with entries \(-2(x_{j+1}-x_j)\) and border \((x_{j+1}-x_j)_j\); the Schur complement is \((x_k-x_1)/2\). The inverse identity follows directly by multiplying \(D_S L\): an interior column is \(-2e_j\), and the first and last columns are \(\mathbf1-2e_j\). Also \(D_S(e_1+e_k)=(x_k-x_1)\mathbf1\).

For diagonal indeterminates \(X=\operatorname{diag}(z_1,\ldots,z_n)\), principal-minor expansion gives \(\det(I-XD)=1-\sum_{|S|\ge2} q(S)z_S\). By the squarefree case of MacMahon's master theorem, \([z_1\cdots z_n]\det(I-XD)^{-1}=\operatorname{per}D\). Expanding the geometric series gives the partition law. The squarefree identity itself follows formally from \(\det(I-XD)^{-1}=\exp(\sum_{m\ge1}\operatorname{tr}((XD)^m)/m)\): only simple cycles survive at squarefree monomials and their unordered collections are permutations.

Vary both orientations of band \(d\) by adding \(t\). The coefficient derivative of the reciprocal determinant can be evaluated by differentiating the partition expansion. Singleton determinants stay zero. At \(t=0\), logarithmic differentiation of the nonsingular block determinant yields the trace of its inverse times the band indicator. The displayed inverse gives \(1/d\) per consecutive gap or full span of length \(d\). On the other hand the permanent derivative is \(2F_d\). This proves the identity.

## A constraint on possible transport proofs

The normalized contribution \(2F_d\) cannot be shown to decrease separately at each fixed block count. At \(n=8\), the block-count contributions to \((2F_1,2F_2)\) are
\[
 (3136,0),\quad (4400416,2187520),\quad
 (41326848,34018560),\quad(7291872,12871680)
\]
for one through four blocks. The last increase occurs in the all-pairs subfamily. A transport respecting block count and proving each individual inequality is therefore impossible. The accompanying exact program enumerates unordered blocks through their least element and retains the required factorial weights.

A local suffix switch illustrates the obstruction more geometrically. Suppose one block starts at \(L_A\), has a marked, unweighted consecutive gap from \(i\) to \(j\), and ends at \(E_A\). A second block starts at \(L_B\), has a previous point \(k<j-1\), then contains \(j-1\) and ends at \(E_B\). Switch the two color suffixes from \(j-1\) onward. The marked gap shortens by one and the unmarked incoming gap of the second color increases from \(j-1-k\) to \(j-k\). The span factors change from \((E_A-L_A)(E_B-L_B)\) to \((E_B-L_A)(E_A-L_B)\), which can shrink. For example use \(A=\{6,8,13\}\), \(B=\{0,7,9\}\), \(i=6,j=8,k=0\). The relevant weight changes from \(7\cdot7\cdot9=441\) to \(8\cdot3\cdot13=312\). Other internal gap factors agree. The complement can be covered by any fixed blocks. The full marked-gap identity is exact; neither a fixed-block transport nor this single suffix replacement gives the desired all-orders comparison.
