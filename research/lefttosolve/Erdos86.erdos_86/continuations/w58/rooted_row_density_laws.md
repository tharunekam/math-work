# Rooted face densities and the low Fourier levels of extremizing rows

Let \(P_k\) be the largest edge density of a square-free \(k\)-cube, and let \(p_*=\lim_kP_k\). The limit exists by averaging coordinate facets. In a square-free \(n\)-cube \(H\), write \(f_i(x)\in\{0,1\}\) for retention of the edge in direction \(i\), \(p_i=\mathbb E f_i\), and \(p=n^{-1}\sum_i p_i\). The function \(f_i\) ignores its own coordinate. Choose an \(m\)-dimensional coordinate face uniformly, mark a uniformly random direction of that face, and let \(Q_m\) be the fraction of edges in the marked direction retained within that face.

**The law on growing sublinear faces.** Fix \(m_n\to\infty\) with \(m_n/n\to0\), and any \(0\le p\le p_*\). The possible weak limits of \(Q_{m_n}\), on individual square-free graphs of density tending to \(p\), are exactly the probability measures on \([0,p_*]\) with mean \(p\). For a density-extremizing sequence \(Q_{m_n}\to p_*\) in mean square for *every* \(m_n\to\infty\), including faces of linear dimension.

**Sharp Fourier bound.** Use the uniform Walsh coefficients \(\widehat f_i(S)\) on the other \(n-1\) bits. For every prescribed \(d_n\to\infty\) with \(d_n/n\to0\), the largest possible limit superior of
\[
     W_{\le d_n}=\frac1n\sum_i
        \sum_{1\le |S|\le d_n}\widehat f_i(S)^2
\]
at density \(p\) is exactly \(p(p_*-p)\). The upper bound also holds if the between-direction variance \(n^{-1}\sum_i(p_i-p)^2\) is added to \(W_{\le d_n}\). The extremal-density case therefore forces all sublinear nonconstant levels to have vanishing mean mass in every extremizing sequence. The result constrains the original rows without changing the graph.

## Finite restriction and a constructive density increment

For \(1\le k\le m\le n\) one has
\[
 \Pr(Q_m>P_k)\le (k-1)/m,\qquad
 \operatorname{Var} Q_m\le p(P_k-p)+(1-P_k)(k-1)/m.                  \tag{1}
\]
Indeed in any fixed \(m\)-face, averaging the densities of subfaces on a chosen set of \(k\) directions gives the mean of the chosen rows. Thus at most \(k-1\) rows exceed \(P_k\). This tail argument already appears in [the fixed-shell overlap result](fixed_radius_pair_overlap.md). Also \(\mathbb E Q_m=p\), and \(q^2\le P_kq+(1-P_k)\mathbf1_{\{q>P_k\}}\) on \([0,1]\). Taking \(k\to\infty\) with \(k=o(m)\) gives the support and mean restrictions on every limit. At \(p=p_*\) these determine a single point.

One can extract an actual denser face, without knowing \(P_k\). Let \(D\) be the maximum density of a \(k\)-dimensional face of the given \(H\); the same proof gives \(\mathbb E Q_m^2\le Dp+(1-D)(k-1)/m\). If \(p>(k-1)/m\), it follows that
\[
 D\ge \frac{\mathbb E Q_m^2-(k-1)/m}{p-(k-1)/m}.                  \tag{2}
\]
In an individual sampled \(m\)-face, choose its \(k\) largest row means, then choose the densest assignment of the other \(m-k\) bits. Maximize this construction over the sampled \(m\)-faces and call its attained density \(D'\). No \(m\)-face has \(k\) row means exceeding \(D'\), since their top-\(k\) average would also exceed it. The proof of (2) therefore applies to \(D'\) itself and certifies the increment for an actual output of the construction.

Averaging out the other \(m-1\) free bits kills every Walsh term meeting their coordinate set. Orthogonality on the fixed bits gives the exact identity
\[
 \operatorname{Var}Q_m=\frac1n\sum_i(p_i-p)^2+
 \frac1n\sum_i\sum_{S\ne\varnothing}
 \frac{\binom{n-1-|S|}{m-1}}{\binom{n-1}{m-1}}\,\widehat f_i(S)^2. \tag{3}
\]
A binomial numerator with too few available coordinates is zero. For \(|S|\le d\), the multiplier is at least \(1-(m-1)d/(n-1)\) by a union bound. Given \(d_n=o(n)\), choose \(m_n\to\infty\) with \(m_nd_n/n\to0\), then choose \(k_n\to\infty\) with \(k_n/m_n\to0\). Equations (1)–(3) prove the upper Fourier bound. They also show that positive sublinear spectral mass \(w\) along a sequence of density \(p>0\) certifies actual growing coordinate subfaces of asymptotic density at least \(p+w/p\), along a subsequence attaining that mass.

## Realizing each conditional law

Use \(\ell_n\to\infty\) coordinates as a selector, with \(\ell_nm_n/n\to0\). Delete all edges in these directions. The graph is now a disjoint union of coordinate facets of dimension \(N=n-\ell_n\), one for each of the \(2^{\ell_n}\) selector values. Choose target numbers \(r_a\in[0,p_*]\) whose uniform empirical measure on these values tends weakly to the desired measure \(\nu\) (for example use its equally spaced quantiles). In every facet start from the same density-maximizing \(N\)-cube and retain each of its edges independently with probability \(r_a/p_*\). We have \(p_*\ge1/2\), so the ratio is defined. Every resulting graph is square-free.

With probability \(1-o(1)\) a sampled \(m_n\)-face uses no selector coordinate. Conditional on this event the uniform selector value \(a\) and the uniform marked subface in the data coordinates are independent. Its unthinned row mean tends in \(L^2\) to \(p_*\) by (1). Conditional on that subface, the thinned mean has mean equal to \(r_a/p_*\) times its unthinned mean, with variance at most \(1/(4\cdot2^{m_n-1})\). Consequently the joint average of \((Q_{m_n}-r_a)^2\) tends to zero, assigning any selector value on the exceptional faces. Choose a deterministic thinning at each \(n\) with discrepancy no larger than this joint expectation. Then \(Q_{m_n}\) converges in law to \(\nu\); its mean also converges to \(\int r\,d\nu=p\), which is precisely the density of the corresponding graphs in the limit.

For sharpness of the Fourier result use \(\ell_n\le d_n\), \(\ell_n\to\infty\), \(\ell_n=o(n)\). Fill a fraction \(\theta_n\to p/p_*\) of selector facets with the same \(N\)-cube maximizer and leave the rest empty. On every data axis \(i\), the conditional edge mean given all selector bits is \(p_i^{\rm base}\) times the selector indicator. All its nonconstant Walsh terms have level at most \(\ell_n\), with squared sum \(\theta_n(1-\theta_n)(p_i^{\rm base})^2\). Averaging over data axes and using Jensen gives the lower limit \(p(p_*-p)\). At the two endpoint densities the zero lower bound is immediate.

## A sharp noise test on the original graph

Let \(Y\) be obtained from uniform \(X\) by independently flipping each bit with probability \((1-\rho_n)/2\), where \(\rho_n\to1\) and \(n(1-\rho_n)\to\infty\). At limiting density \(p\), the set of attainable limits of the same-direction two-edge probability
\[
            U_n=\mathbb E_{i,X,Y} f_i(X)f_i(Y)
\]
is the entire interval \([p^2,pp_*]\). At extremal density all sequences have \(U_n\to p_*^2\), even when the expected number of flipped bits diverges arbitrarily slowly.

Indeed \(U_n=\mathbb E_i\sum_S\rho_n^{|S|}\widehat f_i(S)^2\). Its constant term is at least \(p_n^2\), where \(p_n\) is the current density. Choose \(d_n=o(n)\) with \(d_n(1-\rho_n)\to\infty\); the squared mass above that cutoff contributes \(o(1)\). The upper Fourier bound, including between-direction variance, gives \(\limsup U_n\le p^2+p(p_*-p)\).

For a desired value \(u\) in the interval, choose a probability measure on \([0,p_*]\) with first two moments \(p,u\), by interpolating the point mass at \(p\) and the two-endpoint distribution with that mean. In the selector construction take \(\ell_n\to\infty\) with \(\ell_n(1-\rho_n)\to0\) and \(\ell_n=o(n)\). The two vertices have the same selector value except with probability \(o(1)\), and a typical direction is in the data block. Their two data edges are distinct except with probability at most \(((1+\rho_n)/2)^{n-\ell_n-1}=o(1)\). Thus independent thinning on a common selector value \(a\) multiplies the expected two-edge probability by \((r_a/p_*)^2\), up to \(o(1)\). The maximizing base graphs have noise probability tending to \(p_*^2\) by the upper and lower bounds already proved. The resulting expected \(U_n\) tends to \(u\). The density and \(U_n\) both concentrate about their thinning means: a single edge change affects them by at most \(1/(n2^{n-1})\) and \(2/(n2^{n-1})\), respectively, so the bounded-differences inequality applies. Select one outcome with both limits.

Consequently at density \(1/2\), a limiting noise covariance of \(w>0\) would imply \(p_*\ge1/2+2w\). The largest possible covariance is exactly \((p_*-1/2)/2\). This connects a test on two edges in the same direction to the unrestricted density, without requiring the construction of two different extremizers.

## A single coordinate witness on the half-density slice

For a distinguished axis \(j\), consider the average of \(|\widehat f_i(\{j\})|\) over \(i\ne j\). The supremal limiting value of the largest of these averages at density \(p\) is exactly \(\min(p,p_*-p)\). Indeed if \(a_i,b_i\) are the means on the two \(j\)-facets, the coefficient is \((a_i-b_i)/2\). At most \(k-1\) rows in either facet exceed \(P_k\), uniformly in \(j\). For their other rows,
\[
 |a_i-b_i|/2\le\min((a_i+b_i)/2,\,P_k-(a_i+b_i)/2).
\]
The omitted \(j\)-direction changes the overall density by at most \(1/n\). Average, absorb \(O(k/n)\) from the exceptional rows using boundedness, and let \(k\to\infty\) slowly. For sharpness fill the two facets with square-free graphs of limiting densities \(p\pm\min(p,p_*-p)\) and omit \(j\)-edges. Such graphs exist by thinning maximizers and selecting a realization of the required density. The absolute average dominates the absolute difference of the two facet means divided by two.

At \(p=1/2\) the maximal common-singleton signal is precisely \(p_*-1/2\), and the maximal sublinear Fourier mass is \((p_*-1/2)/2\). Either quantity vanishes exactly when the unrestricted Erdős 86 conjecture holds. The results characterize two ways a half-density sequence could witness a counterexample. They leave the existence of such a sequence open.

The exact replay constructs every square-free graph through \(Q_3\), compares the conditional second moment with its full Walsh expansion, checks both finite estimates, and verifies the selector formula directly.
