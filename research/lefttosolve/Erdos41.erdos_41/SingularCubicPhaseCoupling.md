# A singular physical spectrum requires coherent off-diagonal cubic terms

Let \(H=L^2(\mu)\) for a compact nonatomic physical rank spectrum \(\mu\). Suppose the physical Fourier extension estimate \(\int_{\mathbb R}|\widehat{f\mu}|^6\le C\|f\|_H^6\) holds and let \(U_t f(x)=e(tx)f(x)\). Use the positive full cubic defect \(B\) and its mixed fourth and sixth identities from [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md). For a true bounded-cubic tangent, \(B\) is invariant under simultaneous physical modulation and its scalar form dominates \(\int|\widehat{f\mu}|^6\). The latter is strictly positive for each nonzero \(f\).

Fix any orthonormal coordinate basis \((v_i)\). In the normalized unordered cubic monomial basis let \(B_{\mathrm{diag}}\) denote the diagonal operator with entries equal to those of \(B\). For every bounded nonzero \(f\) supported on a singular component of \(\mu\),
\[
 \frac1T\int_0^T \left\langle B_{\mathrm{diag}}(U_t f)^{\otimes3},
    (U_t f)^{\otimes3}\right\rangle dt \longrightarrow0.             \tag{1}
\]
By contrast the same integrand using \(B\) rather than its diagonal has a constant strictly positive value. There can therefore be no finite positive-semidefinite domination \(B\le K B_{\mathrm{diag}}\) in any basis. The ratio of the full scalar form to the diagonal scalar form tends to infinity in Cesàro probability along the modulation orbit, with positive numerator and the usual infinite ratio at a zero denominator.

## The estimate for each coordinate system

Put \(p_i=|\langle x,v_i\rangle|^2\) and
\(c_{ijk}=\langle B(v_i\odot v_j\odot v_k),v_i\odot v_j\odot v_k\rangle\).
For each fixed \(i\), the matrix of nonnegative entries \(c_{ijk}\) in \(j,k\) has \(\ell^2\) operator norm at most 3 by [the weighted Gram identity](CompressedSixthDefectSummability.md). This controls arbitrarily dependent coordinate radii. It uses the actual full-system fourth moment and positivity of cubic defect.

If \(m_{ijk}\in\{1,3,6\}\) is the number of distinct permutations, the unit vector on that unordered monomial is \(\sqrt{m_{ijk}}\ v_i\odot v_j\odot v_k\). Expanding the diagonal scalar form and passing to ordered triples gives
\[
 0\le\langle B_{\rm diag}x^{\otimes3},x^{\otimes3}\rangle
 =\sum_{i,j,k}m_{ijk}c_{ijk}p_i p_j p_k
 \le18\|p\|_1\|p\|_2^2.                                              \tag{2}
\]
All sums pass from finite systems by nonnegativity. Independent-coordinate innovations give only a special case. If the field law is invariant under arbitrary independent coordinate phase changes, its cubic moment operator, and hence its defect, is diagonal in these coordinates, since distinct unordered monomials have different phase characters.

## Spreading of a singular modulation orbit

We recall the singular-orbit argument so that (1) can be applied with changing coordinate systems. Fix \(\epsilon>0\) and a compact null set carrying all but \(\epsilon^2\) of \(|f|^2\mu\). At mesh \(\eta/T\), the number of intervals meeting this compact set is \(o(T)\) for each fixed \(\eta>0\). Span the corresponding restrictions of \(f\) to obtain a subspace \(V_T\) of dimension \(o(T)\). For \(0\le t\le T\), a phase constant on each interval approximates \(U_t f\) in \(H\) to error at most \(\epsilon+2\pi\eta\|f\|\). For any orthonormal system, \(\sum_i\|\mathrm{proj}_{V_T}v_i\|^2\le\dim V_T\). There are at most \(o(T)\) coordinate vectors with projected norm above a fixed positive threshold. The sixth integral over all real \(t\) of each corresponding coefficient \(\langle U_t f,v_i\rangle\) is at most \(C\|f\|_\infty^6\), by extension applied to \(f\overline{v_i}\). On all remaining coordinates, \(\sup_t p_i(t)\) can be made arbitrarily small while \(\sum_i p_i(t)\le\|f\|^2\). It follows that \(T^{-1}\int_0^T\sum_i p_i(t)^3\,dt\to0\). The estimates are uniform in the orthonormal system. Cauchy–Schwarz gives \(\sum_i p_i^2\le(\sum_i p_i)^{1/2}(\sum_i p_i^3)^{1/2}\). Insert this into (2) and average to obtain (1).

## Stationary mixtures and finite coupling blocks

Suppose a proposed escape admits \(B=\int B_\omega\,dP(\omega)\), where each component is a positive cubic defect of a field with the stated moment bounds and \(0\le B_\omega\le6I\). The component bases may be random, and only the resulting operator needs to be stationary. If \(B_\omega\le K_\omega(B_\omega)_{\rm diag}\) in some component basis with \(K_\omega<\infty\) almost surely, then (1), the scalar bound \(6\|f\|^6\), and dominated convergence force zero average escape for each singular bounded input. No integrability of \(K_\omega\) is needed. This contradicts the physical principal lower for a true tangent with a singular spectral component.

For a positive operator, \(|B_{IJ}|^2\le B_{II}B_{JJ}\). If its monomial matrix has at most \(L\) nonzero entries per row, this inequality and \(2ab\le a^2+b^2\) give \(B\le L B_{\mathrm{diag}}\). Uniformly bounded blocks are one such case. Thus merely allowing dependence between finitely many monomials at a time cannot repair a diagonal model. A true singular tangent must permit arbitrarily large coherent off-diagonal contributions. The argument also excludes a stationary mixture of independently phase-invariant models even if their coordinate magnitudes have arbitrary joint laws satisfying the moment bounds. It leaves genuinely unrestricted nonlinear phase dependence open.
