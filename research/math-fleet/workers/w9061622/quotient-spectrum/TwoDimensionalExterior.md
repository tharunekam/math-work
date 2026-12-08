# The exterior adjacency excludes quotient degrees 6, 8, 10 and 12

Consider the same family and notation as in TwoExteriorRankBound.md. Assume \(q\in\{6,8,10,12\}\). Put \(H=q^2+q+1\) and \(\lambda=4p-H>0\). Write the host adjacency as \(\left(\begin{smallmatrix}C&B\\B^\mathsf T&E\end{smallmatrix}\right)\), with the exterior block \(E\) on \(s\) vertices. Set \(k=B^\mathsf T\mathbf1\), \(t=E\mathbf1\), and \(m=\operatorname{tr}(E^2)=\mathbf1^\mathsf T E\mathbf1\). We distinguish the all-ones vector of each dimension by context.

Every core-exterior pair has exactly one common neighbor, so \(CB+BE=J\). Each core vertex sees \(q+1\) vertices in the core and two in the exterior. Hence
\[
 Ek=4p\mathbf1-(q+1)k,\quad \mathbf1^\mathsf T k=8p,\quad
 k^\mathsf T k=4p\lambda,\quad t^\mathsf T k=4p(s-2q-2).
\]
The norm identity is the principal Gram eigenvalue on the normalized component-constant space. The last identity follows by summing the first. Nonnegativity of \(k^\mathsf T E k\) gives \((q+1)\lambda\le8p\); summing \(k_w^2\le\lfloor4p/(q+1)\rfloor k_w\) gives \(\lambda\le 2\lfloor4p/(q+1)\rfloor\). The exterior wedge bound yields the previously established lower bound \(m\ge(q+1)(s-2q-2)\); this lower bound also follows directly by summing the pointwise upper bound on \(k_w\).

Between exterior vertices, four-cycle-freeness gives the entrywise inequality \(E^2+B^\mathsf T B\le J+\operatorname{diag}(t+k-\mathbf1)\). Pair it with the nonnegative vectors \(\mathbf1,k\). The terms on the left are \(4pm-(q+1)t^\mathsf T k\) and \(2k^\mathsf T k\), respectively. Substitution gives
\[
 m\le (q+4)s-2(q+1)(q+2)-\lambda-2.
\]

## Transfer and compression

On each of the three nonprincipal residual spaces described in TwoExteriorRankBound.md choose orthonormal eigenvectors \(v\) of \(C\) with \(BB^\mathsf T v\ne0\). All these vectors are perpendicular to the core constants. Transposing the off-diagonal identity gives \(E B^\mathsf T v=-B^\mathsf T C v\), so their nonzero images are eigenvectors of \(E\), with the opposite eigenvalues. They are pairwise orthogonal because \(BB^\mathsf T\) is diagonal on the chosen basis. Their combined contribution to \(\operatorname{tr}(E^2)\) is exactly
\[
 e=qr_0+(q+4)r_1+(q+2)r_2-(H+4p).
\]
The span of the images is perpendicular to \(k\) because the core constants form a separate Gram eigenspace. Its orthogonal complement is \(E\)-invariant. The displayed formula for \(Ek\) shows this complement contains both \(k\) and \(\mathbf1\).

Write \(g=16p\), \(a=8p-(q+1)\lambda\), \(b=s\lambda-16p\). Both \(a,b\) are nonnegative. With \(u=k/\|k\|\), decompose \(\mathbf1=\sqrt{g/\lambda}\,u+\sqrt{b/\lambda}\,v\). When \(b>0\), \(u,v\) are orthonormal. In this order, the two-dimensional compression of \(E\) has diagonal entries and squared off-diagonal entry
\[
 \rho=\frac a\lambda,\qquad
 \eta=\frac{m\lambda^2-g(a+b)}{b\lambda},\qquad
 \beta^2=\frac{4pb}{\lambda^2}.
\]
Indeed the identity for \(Ek\) gives \(\rho\) and \(\beta>0\). Expanding \(\mathbf1^\mathsf T E\mathbf1=m\) gives \(\eta\). Frobenius norm on an orthogonal compression is at most the norm on its invariant ambient complement. Thus \(m\ge e+\rho^2+2\beta^2+\eta^2\). Clearing denominators and completing the square gives
\[
 (2\lambda^2m-c)^2+b^2(4e\lambda^2+4a^2+32pb)
 \le b^2\bigl(b^2+64p(a+b)\bigr),\qquad
 c=b^2+32p(a+b).
\]
For \(b=0\), \(\mathbf1\) is proportional to \(k\) and \(m\lambda^2=16pa\). The same inequality then holds with both sides zero.

## Integer certificate

For these degrees \(q\) is nonsquare, \(q+2\) is nonsquare, and \(q+4\) is square only at \(q=12\). The three trace and conjugacy conditions from TwoExteriorRankBound.md provide integer lower bounds for the ranks and hence for \(e\). The two linear bounds on \(m\) provide an interval \([\ell,h]\). Therefore \(|2\lambda^2m-c|\ge\max\{0,c-2\lambda^2h,2\lambda^2\ell-c\}\). This permits a case check over \((q,p,s)\) without enumerating \(m\). The remaining \(p\) range has at most seven values for each \(q\), by \(H<4p\) and \((q+1)\lambda\le8p\); also \(s\le6q+9\). The Lean module checks every applicable triple, the numerical rank minima, and the implication for arbitrary natural \(p,s,r_0,r_1,r_2,m\). No integral spectral assumption on \(E\) or parity assumption on \(m\) is used.

Together with the complementary higher-degree exclusions, this proves \(q\le4\), \(D\le7\). The graph-to-matrix identities in this note are mathematical arguments; TwoDimensionalExterior.lean formalizes the complete integer endgame conditional on those identities and bounds.
