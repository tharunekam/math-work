# Entropy required for independent row translations to preserve square-freeness

Let \(E\) be the even shore of \(Q_n\), \(n\ge2\), and write \(f_i(x)\in\{0,1\}\) for the retained \(i\)-edge at \(x\in E\). An arbitrary choice of these indicators defines a unique spanning subgraph. Write \(p_i=\mathbb E f_i\) and \(p=\mathbb E_i p_i\). Independently sample \(Z_i\) from a probability law \(\nu_i\) on \(E\) and replace row \(i\) by \(f_i(x+Z_i)\). This preserves every \(p_i\) exactly. Here is a finite lower bound on \(\rho\), the expected fraction of full geometric squares in the resulting graph. The starting graph may be arbitrary.

Put \(D_i=n-1-H_2(\nu_i)\), where entropy is in bits, and \(\bar D=\mathbb E_i D_i\). If \(p\ge 1/2+\varepsilon\) for \(0<\varepsilon<1/2\), then:

* For a common law \(\nu_i=\nu\) of deficit \(D\), let \(q_*=2^{(2\log 2)D/\varepsilon^2}\), where \(\log\) is natural. Whenever \(n\ge q_*/\varepsilon^2\), one has \(\rho\ge\varepsilon^4/q_*\).
* For arbitrary row-specific laws, let \(\tau=\varepsilon^2/2\), \(t=\lfloor (2\log 2)(2\bar D/\varepsilon)/\tau^2\rfloor\), \(s=(\varepsilon/2)(\varepsilon^2/16)^t2^{-t(t+1)/2}\). Whenever \(sn\ge1+8/\varepsilon^2\), one has \(\rho\ge\varepsilon^2s^2/4\).

In particular, for fixed positive excess, \(D=o(\log n)\) in the common-law case or \(\bar D=o(\sqrt{\log n})\) in the row-specific case forces \(\rho\ge n^{-o(1)}\). If every independent selection of translations in the row supports is square-free, then \(\rho=0\), requiring \(D=\Omega_\varepsilon(\log n)\) or \(\bar D=\Omega_\varepsilon(\sqrt{\log n})\), respectively. For a common uniform law on \(S\subseteq E\), \(D=-\log_2(|S|/|E|)\). The statements include arbitrary sets of translations, without requiring closure under addition.

## The square count and its spectral terms

For distinct \(i,j\) put \(v_{ij}=e_i+e_j\in E\) and
\[
 g_{ij}(x)=f_i(x)f_i(x+v_{ij}),\quad
 h_i=\nu_i*f_i,\quad a_{ij}=\nu_i*g_{ij},\quad
 r_{ij}=\mathbb E_x a_{ij}(x)a_{ji}(x).
\]
Convolution here averages the translate by \(Z_i\). Each direction pair and even root specifies a square, with the same multiplicity two for every geometric square. Independence between the shifts in distinct rows gives \(\rho=\mathbb E_{i\ne j}r_{ij}\). In particular square-freeness for every selection in the supports is equivalent to \(\rho=0\). In the case of a common law,
\[
 r_{ij}=\mathbb E_{Z,Z'}\,\mathbb E_x g_{ij}(x)g_{ji}(x+Z+Z')
\]
for independent \(Z,Z'\) of that law. For a square-free seed, independently keeping each original row with probability \(1-u\) and shifting it by a uniform element of a common subspace with probability \(u\) yields exactly \((2u-u^2)\rho\), taking \(\rho\) for the uniform subspace law.

For a threshold \(0<\eta<1\), let \(W_i\) be the linear span in \(\widehat E\) of the characters with \(|\mathbb E_{\nu_i}\chi|>\eta\); its dimension is at most \((2\log2)D_i/\eta^2\). Indeed select a basis from the set of high-bias characters. Under the uniform law their evaluations are independent signs; each evaluation vector has a fiber of size \(2^{n-1-\dim W_i}\). By the entropy chain rule and subadditivity, the sum of the marginal entropy deficits of these signs under \(\nu_i\) is at most \(D_i\). A sign of bias \(b\) has entropy deficit at least \(b^2/(2\log2)\): in natural units the deficit is even with value and derivative zero at \(b=0\), and its second derivative is \(1/(1-b^2)\ge1\). This proves the dimension bound, including the endpoint biases by continuity.

For any subspace \(C\) of characters, let \(P_C\) denote averaging over the cosets of its annihilator. This is the Walsh projection onto \(C\). Fix \(i_0\) and label an axis \(i\) by the values on \(e_i+e_{i_0}\) of a basis of \(C\). If axes \(i,j\) have the same label, then
\[
 P_C a_{ij}\ \ge\ (2P_C h_i-1)_+ = b_i .
\]
Indeed \(g_{ij}\ge f_i+f_i(\,\cdot+v_{ij})-1\); convolution and projection preserve order and commute with translations, and the translation acts trivially after this projection. Also \(a_{ij}\ge0\). In particular \(\mathbb E b_i\ge (2p_i-1)_+\).

For \(C=W_i\cap W_j\), Parseval and the convolution identity give
\[
 \left|r_{ij}-\langle P_Ca_{ij},P_Ca_{ji}\rangle\right|\le \eta/4 .
\]
Outside \(C\) at least one characteristic function of the two measures is at most \(\eta\) in absolute value. The absolute sum of products of the nonconstant Fourier coefficients of \(g_{ij},g_{ji}\) is at most \(1/4\), by Cauchy–Schwarz and the variance bound for indicators. With a common law the error improves to \(\eta^2/4\) since both characteristic functions are then the same. All Fourier coefficients of functions use the normalized uniform measure on \(E\); the characteristic function of \(\nu_i\) uses the probability measure \(\nu_i\) itself.


## The exact full-translation count region

For a uniform common law on the whole even shore, \(\rho=0\) exactly when for every \(i\ne j\) at least one of \(g_{ij},g_{ji}\) vanishes identically. If \(p_i>1/2\), then \(\mathbb E g_{ij}\ge2p_i-1>0\) for every \(j\ne i\), so at most one row can exceed half density. Conversely, every integer count vector in \(\{0,\ldots,2^{n-1}\}^n\) with at most one entry above \(2^{n-2}\) can be realized with \(\rho=0\). On every other axis choose the required number of edges from its parity row \(f_i(x)=\bigoplus_{j\ne i}x_j\). That parity row has exactly \(2^{n-2}\) edges. Neither it nor any subset contains both opposite \(i\)-edges of a square, because flipping a transverse bit changes its value. The exceptional axis can use an arbitrary set of the requested size. This realizes every specified count and remains square-free after all independent translations. Thus the exact largest density in this class is \((n+1)/(2n)\); for nonnegative weights \(w_i\) the maximum of \(\sum_i w_i p_i\) is \((\sum_iw_i+\max_i w_i)/2\).

In fact the minimum expected full-square fraction under full uniform independent row translations, over arbitrary seeds realizing any prescribed count vector, is exactly \(\mathbb E_{i\ne j}(2p_i-1)_+(2p_j-1)_+\). Under the uniform law \(a_{ij}\) equals the scalar \(\mathbb E g_{ij}\ge(2p_i-1)_+\). For rows with \(p_i\le1/2\) retain a subset of the parity row. For rows with \(p_i>1/2\) omit a subset of that parity row, making simultaneously missing parallel pairs impossible in any transverse direction. Inclusion–exclusion then gives \(\mathbb E g_{ij}=2p_i-1\). This realizes the lower bound simultaneously in all pairs. A positive lower value concerns arbitrary seed graphs; it does not guarantee a square-free attaining seed.

For a uniform law on a smaller subspace \(K\le E\), let \(l\) be the number of distinct labels \(e_i+e_{i_0}\bmod K\). Exact square-freeness of every independent translate implies \(p\le1/2+l/(2n)\). On each output fiber and in each label class, two distinct conditional row means exceeding \(1/2\) would force positive overlap after the independent translations. Summing the per-class bound over axes and averaging over fibers proves the inequality. This finite bound is sharp for the whole shore as above.

## Common law

Use \(\eta=\varepsilon\) and the common space \(C=W_i\), so there are at most \(q=2^{\dim C}\le q_*\) label classes. For \(J\) a label class let \(m_J=|J|\). The class-weighted sum
\[
 T=\frac1n\sum_J\frac1{m_J}\sum_{\substack{i,j\in J\\i\ne j}}r_{ij}
\]
is bounded below by \((2p-1)^2-q/n-\eta^2/4\). To see this, replace \(r_{ij}\) by \(\mathbb E b_i b_j-\eta^2/4\). Adding diagonal pairs costs at most one per nonempty class before dividing by \(n\). Cauchy–Schwarz with weights \(m_J\) and Jensen give the lower bound \((\mathbb E_{i,x} b_i)^2\) for the completed sum. Under the stated dimension condition \(T\ge 2\varepsilon^2\). Classes with \(m_J<\varepsilon^2 n/q\) have total size at most \(\varepsilon^2n\), hence contribute at most \(\varepsilon^2\) to \(T\). For every remaining class its uniform ordered-pair weight is at least \(\varepsilon^2/q\) times its weight in \(T\), since the ratio of the two pair weights is \(m_J/(n-1)\). Nonnegativity at other pairs proves the claimed bound on \(\rho\).

## Different laws in different rows

There are at least \(\varepsilon n\) axes with \(p_i\ge1/2+\varepsilon/2\). By Markov's inequality discard at most \(\varepsilon n/2\) axes with \(D_i>2\bar D/\varepsilon\); if \(\bar D=0\), nothing is discarded. Start with the remaining \(m\ge\varepsilon n/2\) high axes and \(C=0\). At every stage all \(W_i\) in the chosen pool contain \(C\), all its axes have the same label on \(C\), and the dimensions of the \(W_i\) are at most \(t\). Use threshold \(\eta=\tau=\varepsilon^2/2\). Call a pair bad if \(W_i\cap W_j\) properly contains \(C\). On the other pairs the previous estimate applies directly.

If the bad fraction is at most \(\varepsilon^2/4\) and \(m\ge1+8/\varepsilon^2\), the mean of \(r_{ij}\) over all distinct pool axes is at least \(\varepsilon^2/2\). Indeed \(b_i=(2P_Ch_i-1)_+\in[0,1]\) has mean at least \(\varepsilon\) for every chosen axis, so
\[
 \mathbb E_{i\ne j\ {\rm in\ pool}}\mathbb E b_i b_j
 \ge \varepsilon^2-\frac1{m-1}.
\]
This follows by completing the square of \(\sum_i b_i\), followed by Jensen. Dropping the bad pairs loses at most \(\varepsilon^2/4\), and the spectral error on the others is at most \(\tau/4=\varepsilon^2/8\). The actual bad-pair overlaps are nonnegative.

Otherwise some \(i\) has more than \((\varepsilon^2/4)(m-1)\) bad neighbors. Each such \(W_j\) contains one of the nonzero cosets in \(W_i/C\) as a whole. There are fewer than \(2^{t-\dim C}\) choices. Adjoin one shared coset representative to \(C\) and retain its neighbors in the larger of the two possible new label classes. This retains at least \(m(\varepsilon^2/16)2^{-(t-\dim C)}\) axes. After at most \(t\) such steps proper intersections are impossible. The pool always has size at least \(sn\), by multiplying these factors, so its large-size condition remains valid. Its ordered distinct pairs account for at least \(s^2/2\) of all such pairs. This proves the second lower bound.


The row-specific estimate also allows an independent invertible affine reindexing \(x\mapsto T_i x+B_i\) of the even-shore domain in each row. Let \(D_i^{\rm aff}=\log_2|\operatorname{AGL}(E)|-H_2(T_i,B_i)\). Condition on the linear parts and replace \(f_i\) by \(f_i\circ T_i\), without changing \(p_i\). The remaining independent translation \(T_i^{-1}B_i\) has conditional deficit \(n-1-H_2(B_i\mid T_i=t_i)\). The expected mean of these conditional deficits is at most \(\mathbb E_i D_i^{\rm aff}\) by the entropy chain rule. With probability at least \(1/2\) it is at most twice that value; the zero-deficit case is immediate. Applying the previous bound on those linear parts gives its conclusion with \(2\mathbb E_iD_i^{\rm aff}\) in place of \(\bar D\) and an extra factor \(1/2\) in the expected fraction of full squares. This covers arbitrary probability distributions on the row-wise invertible affine maps.

The companion replay checks all 125 candidate three-cube count vectors: exactly 81 are realizable with full-translation immunity, among 2,354 such labelled graphs. Its other integer checks cover the spectral product inequality for common and differing translation laws, the projected two-event bound when the core labels agree, and equality between the convolution formula and full squares in literal independently shifted graphs. These results give necessary conditions on shift-stable families; the unrestricted Erdős 86 supremum remains open.

## An unconditional lower bound for approximating individual rows

Let \(G\) be square-free. For \(0<\gamma<1\), count the axes satisfying both of the following conditions:

* \(2p_i-1\ge\gamma\).
* Some Boolean function of at most \(r\) linear parities on \(E\), with the parities and the function chosen separately for each row, disagrees with \(f_i\) on at most \(\gamma^2/32\) of \(E\).

The count is strictly less than
\[
 M(\gamma,r)=(1+4/\gamma^2)(16/\gamma^2)^r2^{r(r+1)/2}.
\]
In particular, for any fixed \(c<\sqrt2\), all but \(o(n)\) axes of signed bias at least \(\gamma\) have disagreement greater than \(\gamma^2/32\) with every such approximation using \(r=\lfloor c\sqrt{\log_2 n}\rfloor\) parities. This statement requires only square-freeness of the original graph.

For each counted row \(i\), choose an approximating function and write \(K_i\) for the common kernel of its parities. Independently translate row \(i\) by a uniform element \(Z_i\) of \(K_i\). If its approximation error is \(e_i\), then \(\Pr_{x,Z_i}[f_i(x+Z_i)\ne f_i(x)]\le 2e_i\), since the approximant takes identical values at the two sampled points. The same bound holds with the point \(x+v_{ij}\) in place of \(x\). Since each original square has a missing edge, the union bound gives the uniform **individual-pair** estimate \(r_{ij}\le4(e_i+e_j)\le\gamma^2/4\). This estimate applies to whichever axes a later thinning retains.

Repeat the row-specific core argument above on these axes with \(W_i=K_i^\perp\), so \(\dim W_i\le r\). Each translated two-edge flag has Fourier support exactly contained in \(W_i\), and for a good pair the inner product equals its common-core projection without a spectral error. At any stage with pool size \(m\ge1+4/\gamma^2\), if the bad-pair fraction is at most \(\gamma^2/4\), the average of \(r_{ij}\) is at least \(\gamma^2-1/(m-1)-\gamma^2/4\ge\gamma^2/2\). This contradicts the preceding individual-pair bound. Otherwise the enlargement of a core of dimension \(d\) retains at least \(m(\gamma^2/16)2^{-(r-d)}\) axes with common label. Starting with \(M(\gamma,r)\) axes preserves the required pool size for all \(r\) enlargements. At dimension \(r\) every pair is good. This proves the finite bound, and \(\log_2 M(\gamma,r)=r^2/2+O_\gamma(r+1)\) gives its asymptotic form.

There is a corresponding lower bound for individual-row Fourier entropy. Use Parseval normalization for \(X_i=2f_i-1\), so its squared Walsh coefficients form a probability measure. For any character subspace \(W\) of dimension at most \(r\), the optimal Boolean predictor from \(W\) has error \(\mathbb E(1-|P_WX_i|)/2\). The Walsh mass outside \(W\) is \(\mathbb E(1-(P_WX_i)^2)\), at least twice that error. Hence on every high-bias row outside the exceptional set, more than \(\gamma^2/16\) of the mass lies outside even the span of its \(r\) largest atoms. Each omitted atom has mass at most \(1/r\), so the Shannon entropy of its squared Walsh coefficients is at least \((\gamma^2/16)\log_2 r\) for \(r\ge1\). When \(p\ge1/2+\varepsilon\), at least \(\varepsilon n\) rows have \(2p_i-1\ge\varepsilon\). Taking \(\gamma=\varepsilon\) gives mean individual-row Fourier entropy \(\Omega_\varepsilon(\log\log n)\). The positive lower bound is for directional row functions themselves and requires neither auxiliary translation immunity nor a selected extremizing sequence.

## Approximate translation symmetries and parity sketches

For a Boolean function \(f\) on a finite binary vector space \(E\), let \(d(f,g)\) be normalized Hamming distance. Write \(R_f(e)\) for the least dimension of a parity sketch approximating \(f\) to distance \(e\), and put
\[
 D_f(h)=-\log_2\Pr_{z\in E}\{d(f,f(\cdot+z))\le h\}.
\]
For \(0<t<1\), set \(I(t)=1-H_2((1-t)/2)>0\), where \(H_2(u)\) is binary entropy. The two complexity measures satisfy
\[
 D_f(2e)\ \le\ R_f(e)\ \le\
 \left\lfloor D_f((1-t)e)/I(t)\right\rfloor.
\]
For the first inequality the kernel of an \(r\)-dimensional sketch has measure \(2^{-r}\). Every shift in that kernel changes the row on at most twice the sketch's prediction error.

For the converse take \(\nu\) uniform on the translation ball of radius \(h=(1-t)e\). Let \(W\) be the span of characters with \(\mathbb E_\nu\chi>t\). As in the entropy argument above, a basis of these characters uses at least \(I(t)\) entropy deficit per element by subadditivity, giving \(\dim W\le D_f(h)/I(t)\). For \(X=2f-1\), Parseval yields the exact identity
\[
 \mathbb E_{z\sim\nu} d(f,f(\cdot+z))
 =\frac12\sum_\chi \widehat X(\chi)^2(1-\mathbb E_\nu\chi).
\]
Every character outside \(W\) contributes a factor at least \(1-t\), so the Walsh mass outside \(W\) is at most \(2h/(1-t)\). The best Boolean predictor from \(W\) has error \(\mathbb E(1-|P_WX|)/2\le\mathbb E(1-(P_WX)^2)/2\), at most \(h/(1-t)=e\). The proof equally permits an arbitrary nonempty set of shifts with mean disagreement at most \(h\), in place of the entire translation ball.

With \(t=1/2\) and \(I=1-H_2(1/4)\), a square-free graph has fewer than \(M(\gamma,r)\) axes with signed bias at least \(\gamma\) whose \(\gamma^2/64\)-translation ball occupies at least \(2^{-Ir}\) of the even shore. Thus for every fixed \(c<\sqrt2\) and every fixed \(\gamma>0\), for all but \(o(n)\) high-bias axes this fraction is less than \(2^{-I\lfloor c\sqrt{\log_2 n}\rfloor}\). A maximal set of pairwise translates at mutual distance greater than \(\gamma^2/64\) covers the whole orbit by balls of that radius. Translation invariance gives every ball the same measure, so each such row has more than \(2^{I\lfloor c\sqrt{\log_2 n}\rfloor}\) pairwise separated translates. These are necessary conditions for the unmodified original graph.

### Shattering and robustness under row edits

Approximation of a set of bounded translate VC dimension by a union of subgroup cosets is an established arithmetic regularity theorem. Alon, Fox and Zhao prove it for all finite abelian groups of bounded exponent, with index at most \(\varepsilon^{-d-o(1)}\) for fixed exponent and VC dimension \(d\) as \(\varepsilon\) tends to zero. The binary argument below gives explicit dependence on growing \(d\) and combines it with square-freeness of the cube. [Alon, Fox and Zhao, Theorem 1.1](https://web.math.princeton.edu/~nalon/PDFS/arithregbip3.pdf)


Let \(d\) be the VC dimension of the family of translates of \(f\). For \(0<h\le1\),
\[
 D_f(h)\le 2d\log_2\!\bigl(\mathrm e(1+3/h)\bigr).
\]
Indeed a maximal \(h\)-separated family of size \(P\) covers all translates, giving \(D_f(h)\le\log_2 P\). For \(P\ge2\), sample \(k=\lceil 3\ln(P)/h\rceil\) uniform points independently. A fixed pair of translates agrees on all sampled points with probability at most \(\exp(-hk)\). The union bound gives a sample on which all \(P\) restrictions differ. The number of restrictions of a class of VC dimension \(d\) on \(k\) points is at most \(\sum_{j\le d}\binom{k}{j}\). This follows by splitting traces at one point: traces with both possible extensions form a class of VC dimension at most \(d-1\), and Pascal's identity completes induction. For \(1\le d\le k\) the sum is at most \((\mathrm e k/d)^d\), by multiplying each term by \((d/k)^{j-d}\ge1\) and using \((1+d/k)^k\le\exp(d)\). Put \(x=\ln(P)/d\). If \(x\ge1\), this gives \(x\le\ln(\mathrm e(1+3/h))+\ln x\), since \(k/d\le(1+3/h)x\). Using \(\ln x\le x/2\) proves the bound. The cases \(x<1\), \(d>k\), and \(P=1\) follow directly; \(P\ge2\) implies \(d\ge1\).

Consequently, for every fixed \(\gamma>0\), all but \(o(n)\) directions with \(2p_i-1\ge\gamma\) in a square-free graph have translation families of VC dimension \(\Omega_\gamma(\sqrt{\log n})\). In concrete terms, each such row admits that many specified edges whose simultaneous retained/omitted labels can realize every binary pattern by translating the whole row. The same necessity holds after approximating a row by any template \(g\) at Hamming distance at most \(\gamma^2/256\): a packing of translates of \(f_i\) with separation \(h=\gamma^2/64\) produces an equally large packing of translates of \(g\) with separation greater than \(h/2\), by the triangle inequality and translation invariance. Thus an asymptotic density above one half requires many rows a fixed positive distance from every template whose translates have VC dimension \(o(\sqrt{\log n})\). The conclusion allows arbitrary nonlinear templates.
