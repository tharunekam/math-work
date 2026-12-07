# The local law of the physical ordered-triple histogram

Let \(A_n\) be an ordinary integer \(B_3\) set with \(n\) sites. Let \(L_n\to\infty\) satisfy \(n^3/L_n\to\lambda\in(0,\infty)\). In the physical cell \([s/L_n,(s+1)/L_n)\) set \(H_n(x)\) equal to the number of ordered triples in \(A_n^3\) whose sum is \(s\). If the measures \(H_n(x)\,dx\) converge vaguely to \(g(x)\,dx\), then for every continuous compactly supported \(\phi\),
\[
 \lim_n\int\phi H_n^2=6\int\phi g,\qquad
 \lim_n\int\phi|H_n-g|^2=\int\phi g(6-g).
\]
The density \(g\) takes values in \([0,6]\) almost everywhere. For any three disjoint roles, the physical histogram counting one ordered choice from each role takes only the values zero and one. Its corresponding local discrepancy limit is \(\int\phi g(1-g)\). These formulas identify the energy present below the scale of the limiting principal profile.

## Exact finite identity

Fix a finite \(B_h\) set \(A\) and an arbitrary bounded vector of weights \(F:A^h\to\mathbb R^k\). For an integer \(s\), let \(H_F(s)=\sum_{\mathbf a:\sum a_i=s}F(\mathbf a)\). Write \(m(\mathbf a)=\prod_x(\#\{i:a_i=x\})!\) and \(SF(\mathbf a)=\sum_{\sigma\in S_h}F(\mathbf a_\sigma)\). For every function \(\Psi:\mathbb R^k\to\mathbb R\) with \(\Psi(0)=0\) and every scalar weight \(\phi\) on physical sums,
\[
 \sum_s\phi(s)\Psi(H_F(s))=
 \frac{1}{h!}\sum_{\mathbf a\in A^h}m(\mathbf a)\,\phi\big(\textstyle\sum a_i\big)\,
 \Psi\!\left(\frac{SF(\mathbf a)}{m(\mathbf a)}\right).
\]
The \(B_h\) property makes an occupied sum the orbit of one multiset. Each distinct ordering occurs \(m(\mathbf a)\) times in the symmetrization. The orbit has \(h!/m(\mathbf a)\) distinct orderings. Their equal contributions on the right give the physical cell contribution on the left.

For unweighted triples this gives \(R_s\in\{0,1,3,6\}\). The integer \(6R_s-R_s^2\) is 9 for each doubled-site multiset, 5 for a constant triple and 0 otherwise. There are \(n(n-1)\) of the first kind and \(n\) of the second. Thus the positive measure \((6H_n-H_n^2)dx\) has total mass exactly \((9n^2-4n)/L_n\), which tends to zero. Since \(0\le H_n\le6\), the assumed vague convergence extends to integrable tests on compact sets by approximation, including \(\phi g\). Expanding \(|H_n-g|^2\) proves the two limits above. For three disjoint roles the \(B_3\) condition gives at most one ordered representation, so the corresponding identity holds with \(H_n^2=H_n\) exactly.

## Joint weighted limits

Sites may carry any of finitely many colors. Assume the empirical probability law of their scaled positions and colors converges weakly to \(\nu\) on \(X=\mathbb R\times C\), where \(C\) is the finite color set. Let \(p:X\to\mathbb R\) be the position projection and let \(F:X^3\to\mathbb R^k\) be bounded and continuous. Define \(H_{F,n}\) in each physical cell by summing the vector of ordered weights. For every bounded continuous \(\Psi\) with \(\Psi(0)=0\),
\[
 \lim_n\int\phi(x)\Psi(H_{F,n}(x))\,dx
 =\frac{\lambda}{6}\int_{X^3}\!
 \phi(p(x_1)+p(x_2)+p(x_3))\,\Psi(SF(x_1,x_2,x_3))\,d\nu^{\otimes3}.
\]
A continuous \(\Psi\) bounded on the range \(\|y\|\le6\|F\|_\infty\) suffices. Subtract \(\Psi(0)\) on both sides and add \(\Psi(0)\int\phi\) for a general observable. In the finite identity, replacing the cell average of \(\phi\) by its value at the left endpoint costs \(o(1)\), by uniform continuity and \(n^3/L_n=O(1)\). Tuples with a repeated site number at most \(3n^2\); after division by \(L_n\) their total error tends to zero, including the bounded stabilizer factor. The remaining right-hand side is the integral of a bounded continuous function against the third product of the empirical law, times \(n^3/(6L_n)\).

In particular, let \(\kappa\) be an unordered triple of colors, \(m_c\) its multiplicities, and let \(\nu_c\) be the physical-position measure of color \(c\), normalized by the total number of sites. The indicator that a cell contains a distinct-site triple with colors \(\kappa\) converges weakly to the measure
\[
 \frac{\lambda}{\prod_cm_c!}\ \nu_{c_1}*\nu_{c_2}*\nu_{c_3}.
\]
The color-pattern indicators are disjoint. Their joint microscopic distribution is the mixture of the corresponding color-pattern atoms and the empty cell. For disjoint sets of unordered color patterns and their physical indicator histograms \(H_{J,n},H_{K,n}\) with weak densities \(g_J,g_K\), their local centered product consequently tends to \(-\int\phi g_Jg_K\). The product before centering vanishes in every cell.

The physical conclusions use integer bins before modular wraparound; they also apply to a modulus exceeding the span of the relevant sums. At a general critical modulus different unordered triples may share a cell. The modular companion proves the surviving lattice-spacing bound in [CriticalHistogramMesh.md](CriticalHistogramMesh.md). For each bounded continuous physical prediction \(g\), the modular array also satisfies \(\sum_r(R_r-g(r/q))^2\ge\sum_r\operatorname{dist}(g(r/q),6\mathbb Z)^2-9n^2\). At \(q\asymp n^3\), vanishing mean squared error would force the continuous image of \(g\) into \(6\mathbb Z\), hence force \(g\) to be constant. The equidistribution proven for \(q=o(n^3)\) is consistent with these critical-scale fluctuations.

## Sharpness of the color-pattern occupation constraint

Every finite family of measurable pattern profiles \(p_\kappa\ge0\) on \([0,1]\) satisfying \(\sum_\kappa p_\kappa\le1\) can be realized by a sequence of single-label lattice bin arrays at the level of the stated joint moments. Split the \(L\) lattice cells into consecutive blocks of at most \(\lceil\sqrt L\rceil\) cells. In block \(B\), allocate exactly \(\lfloor L\int_Bp_\kappa\rfloor\) cells to each pattern \(\kappa\) and leave any remaining cells empty. The total allocation fits because the block length in cells is \(L|B|\). For a continuous test, the oscillation within each block tends uniformly to zero. The total normalized rounding error per pattern is at most the number of blocks divided by \(L\). Therefore each pattern indicator converges weakly to its prescribed profile. Every function of the joint label vector is a finite linear combination of these indicators and the constant function, which proves the simultaneous assertion for all joint moments of that fixed family.

This construction supplies an array of occupation labels. To recover an actual \(B_3\) set, assigned bins would additionally have to be the individual triple sums of a common set of sites. Continuum principal profiles that satisfy the occupation capacity can meet all these isolated tensor moment identities; further restrictions must use that additive consistency or an additional convergence hypothesis.

## A quantitative consequence of a common affine change of scale

Suppose \(b_i=\lfloor\alpha a_i+\beta\rfloor\), with fixed \(\alpha>1\), and suppose the new row is also \(B_3\). Every slope \(\alpha>3\) from the common-affine collision theorem has this property. Fix any finite vector of role weights, attached to the original indices and carried to the corresponding new indices. The occupied sums of the two rows are in bijection, via their unique unordered site multisets. For matching sums \(s,s'\), the full vectors of ordered representation weights agree exactly and \(|s'-\alpha s|\le 3(|\beta|+1)\). In particular their global physical squared energies agree at each finite rank, for arbitrary real or complex tensor weights.

Write \(H_n,H'_n\) for the raw vector histograms and suppose the original has weak local density \(g\). With \(\phi\ge0\) continuous of compact support, take a scalar linear combination of the roles, or use the squared Euclidean norm. The transported weak density is \(g'(x)=g(x/\alpha)/\alpha\). Its principal energy satisfies
\[
 \int\phi(x/\alpha)|g'(x)|^2\,dx=\alpha^{-1}\int\phi(y)|g(y)|^2\,dy.
\]
Uniform continuity and the bounded difference between matching sums give the same limit \(E_\phi\) for \(\int\phi|H_n|^2\) and \(\int\phi(x/\alpha)|H'_n(x)|^2dx\) whenever either limit exists. For uniformly bounded tensor weights the histograms are uniformly bounded, so weak convergence also controls the cross term against \(\phi g'\). Thus
\[
 \lim_n\int\phi(x/\alpha)|H'_n(x)-g'(x)|^2\,dx
 =E_\phi-\alpha^{-1}\int\phi|g|^2
 \ \ge\ (1-\alpha^{-1})E_\phi .
\]
The inequality uses weak lower semicontinuity of the original quadratic energy. It holds simultaneously in every direction of a finite role vector and hence as a positive-semidefinite covariance inequality. Any slope above three leaves more than two thirds of each nonzero role energy outside its macroscopic principal profile. It concerns bins of one original integer in physical coordinates; tests modulo periods smaller than the cubic spatial scale can still have vanishing relative discrepancy.
