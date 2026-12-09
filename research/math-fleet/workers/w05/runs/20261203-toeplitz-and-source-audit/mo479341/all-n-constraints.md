# Two constraints on every refined meander determinant factor

Let \(n\ge1\). Index \(H_n\) by all \(C_n=\binom{2n}{n}-\binom{2n}{n-1}\) noncrossing perfect matchings of \(2n\) labelled points. Gluing \(u\) to \(v\) produces alternating loops. Give a loop with \(i\) arcs from each matching weight \(p_i\), where \(p_1,\ldots,p_n\) are algebraically independent. The entry is the product of these loop weights. This is precisely the cycle-type convention in the registered statement. Give \(p_i\) weight \(i\), so each entry has weight \(n\). Write \(F_n=\det H_n\). [Stanley’s question](https://mathoverflow.net/questions/479341)

## The coefficient of the highest power sum

Set all \(p_i=q\). Di Francesco, Golinelli and Guitter, *Meanders and the Temperley–Lieb algebra*, §5.2, equation (5.6), give
\[
 D_n(q)=F_n(q,\ldots,q)=\prod_{i=1}^n U_i(q)^{a_i},
 \qquad a_i=B_i-2B_{i+1}+B_{i+2},\quad B_i=\binom{2n}{n-i},
\]
where \(B_i=0\) for \(i>n\). This identity holds in the rational function field, even if a displayed exponent is negative. Their equations (4.1)–(4.2) use \(U_0=1,U_1=q,U_{i+1}=qU_i-U_{i-1}\), or \(U_i(2\cos\theta)=\sin((i+1)\theta)/\sin\theta\). Thus \(U_i\) has a simple zero at zero for odd \(i\) and is nonzero there for even \(i\). Their equations (5.13)–(5.15) already state both the following valuation and the nonsingularity of the connected-meander incidence matrix. [Original paper, §§4–5](https://arxiv.org/pdf/hep-th/9602025#page=20)

For an independent calculation of the valuation, group the three binomial terms by their subscript. This gives
\[
 \sum_{i\ {\rm odd}}a_i
 = 2\sum_{i\ge1}(-1)^{i+1}B_i-B_1.
\]
Binomial symmetry gives \((1-1)^{2n}=(-1)^n(B_0+2\sum_{i\ge1}(-1)^iB_i)=0\). The valuation is consequently \(B_0-B_1=C_n\).

Let \(K_{uv}=1\) if the gluing is a single loop and \(0\) otherwise. Under \(p_i=q\) each matrix entry is \(q K_{uv}+O(q^2)\). The coefficient of \(q^{C_n}\) in the determinant is \(\det K\), which the valuation shows is nonzero. In the refined matrix its \(p_n\) coefficient is exactly \(K\), since a gluing with a loop of half-length \(n\) has no other loop. Hence
\[
 \deg_{p_n}F_n=C_n,\qquad [p_n^{C_n}]F_n=\det K\in\mathbb Q^\times.
\]
Also \(F_n(p_1,0,\ldots,0)=p_1^{nC_n}\), because the specialization is diagonal. Factorizations of a weighted homogeneous polynomial over this positively weighted domain have homogeneous factors, as follows by comparing the least and greatest nonzero weighted degrees on each side. Leading coefficients in \(p_n\) multiply to a nonzero constant. Therefore **every nonconstant factor** \(g\) has positive \(p_n\)-degree \(d\), weighted degree \(nd\), and nonzero constant leading coefficient in \(p_n\). Normalize its pure \(p_1^{nd}\) coefficient to one if desired. Variables outside \(p_1,\ldots,p_n\) cannot occur in a divisor, by degree additivity in each independent variable.

## Exact two-letter specialization

Put \(p_i=x^i+y^i\). Define
\[
 f_j=\binom nj-\binom n{j-1},\qquad
 0\le j\le\lfloor n/2\rfloor,\qquad \lambda_j=(n-j,j).
\]
Then
\[
 F_n[x+y]=D_n(2)\prod_{j=0}^{\lfloor n/2\rfloor}
 \left(\frac{s_{\lambda_j}(x,y)}{n-2j+1}\right)^{f_j^2}.
\]

Indeed, each noncrossing matching gives an odd-to-even permutation \(\sigma_u\). Splitting the action of \(uv\) by label parity shows that \(H_{uv}=p_{\operatorname{type}(\sigma_u^{-1}\sigma_v)}\). The Frobenius character formula expands this as \(\sum_{\lambda\vdash n} s_\lambda\chi_\lambda(\sigma_u^{-1}\sigma_v)\). On two letters all terms vanish except \(\lambda_j\). Choose a unitary representation \(\rho_j\) of dimension \(f_j\) affording \(\chi_{\lambda_j}\), and make the matrix \(T\) whose column \(u\) stacks the flattened matrices \(\rho_j(\sigma_u)\). The character value is the Hilbert–Schmidt inner product of the corresponding two matrices. Hence
\[
 H_n[x+y]=T^*\operatorname{diag}_{j}\big(s_{\lambda_j}(x,y)I_{f_j^2}\big)T.
\]

There are exactly \(C_n\) rows in \(T\). To see this directly let \(b_j=\binom nj\), extended by zero outside \([0,n]\). The differences \(b_j-b_{j-1}\), for \(0\le j\le n+1\), are antisymmetric under \(j\mapsto n+1-j\). Squaring and summing, the first half supplies exactly half the total because any middle difference vanishes. Vandermonde gives \(\sum_j b_j^2=\binom{2n}{n}\) and \(\sum_j b_j b_{j-1}=\binom{2n}{n-1}\). Thus \(\sum_j f_j^2=C_n\), so \(T\) is square. At \(x=y=1\) the matrix is the classical \(G_n(2)\), with nonzero determinant since \(U_i(2)=i+1\). Also \(s_{\lambda_j}(1,1)=n-2j+1>0\). Taking determinants and dividing by their value at \((1,1)\) proves the formula. This derivation applies to the full noncrossing basis of cardinality \(C_n\). A smaller family would give a sum over maximal minors of a rectangular matrix.

In particular, for the homogeneous cyclotomic polynomial \(\Phi_\ell(x,y)=y^{\varphi(\ell)}\Phi_\ell(x/y)\), put
\[
 A=\sum_j j f_j^2,\qquad B_\ell=\sum_{j:\ \ell\mid n-2j+1}f_j^2\quad (2\le\ell\le n+1).
\]
The two-variable Schur formula \(s_{(n-j,j)}=(xy)^j(x^{n-2j+1}-y^{n-2j+1})/(x-y)\) gives
\[
 F_n[x+y]=\kappa_n(xy)^A\prod_{\ell=2}^{n+1}\Phi_\ell(x,y)^{B_\ell},\qquad
 \kappa_n=D_n(2)\prod_j(n-2j+1)^{-f_j^2}>0.
\]
Every factor \(g\) of \(F_n\) therefore specializes to
\[
 g[x+y]=c(xy)^a\prod_{\ell=2}^{n+1}\Phi_\ell(x,y)^{b_\ell},
 \quad c\in\mathbb Q^\times,\quad 0\le a\le A,\quad 0\le b_\ell\le B_\ell.
\]
This uses unique factorization in \(\mathbb Q[x,y]\), irreducibility of homogeneous cyclotomics, and symmetry of \(g[x+y]\), which forces equal exponents on \(x\) and \(y\). The specialization cannot vanish identically, since the product of a divisor and its complementary factor is the nonzero displayed polynomial. If \(d=\deg_{p_n}g\), its degree also imposes \(2a+\sum b_\ell\varphi(\ell)=nd\).

There is a necessary test for an individual factor. Write \(g[x+y]=\sum_{h=0}^{nd}c_hx^{nd-h}y^h\). The coefficient of \(s_{(nd-h,h)}(x,y)\) is \(c_h-c_{h-1}\) for \(0\le h\le\lfloor nd/2\rfloor\), with \(c_{-1}=0\). If these differences take both signs, neither sign of \(g\) is Schur-positive in the full symmetric-function ring. Passing this test loses all coefficients indexed by partitions with more than two rows. The cyclotomic constraints alone do not determine how their factors distribute among the irreducible factors of \(F_n\).

## The December 2026 preprint

Teo 2.0 and Astra 6.2, *Factorization of easy Gram determinants*, §3, Theorem 3.1, fix a boundary word of colors in advance. Admissible noncrossing arches must join endpoints of the same color, and each glued loop receives the variable attached to that prescribed color. Corollary 3.2 and its following paragraph recover the one-color classical determinant and attribute its global product to Di Francesco. The only fixed colorings allowing every noncrossing matching are constant: any two adjacent boundary positions can be joined by an arch in some noncrossing perfect matching, so admissibility of the whole basis forces all neighboring colors equal. Thus on the full matching set this theorem gives one common loop weight. It supplies no formula for Stanley’s independent loop-half-length variables \(p_i\) and no proof of the Schur signs of the refined factors. [Preprint, §3, pp. 6–8](https://hexagonmath.org/pdf/2612.00046v1#page=6)

The full conjecture remains open. The highest-power-sum and two-letter constraints hold in every order. Neither supplies the missing proof that each full multivariate irreducible factor has a Schur-positive sign.
