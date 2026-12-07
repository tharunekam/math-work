# Dependence at every fixed observation horizon of an attained totient cusp

Use the conditional law and notation of the companion proof in worker commit f32b832d87d28fedcea1862a6605e63f5f5eafee. In particular \(r=\varphi(m)/m\), \(m\le Y^\beta\) is squarefree for fixed \(\beta<1/3\), \(Q\) conditions on \(r(1-1/Y)<R\le r\), and \(H=\log Y\). For fixed \(t>1\), let \(Q_t\) be the projection to the prime bits through \(tY\). Uniformly over the stated centers,
\[
  H^2\inf_{P\ {\rm product}}d_{\rm TV}(Q_t,P)
  \ \longrightarrow\ B(t),\qquad
  H^2\inf_{P\ {\rm product}}D(Q_t\Vert P)
  \ \longrightarrow\ B(t),
\]
where
\[
 B(t)=
 \begin{cases}
 \tfrac12(\log t)^2,&1<t\le2,\\
 \pi^2/12-\operatorname{Li}_2(1/t),&t\ge2.
 \end{cases}
\]
For \(t\le1\) the coefficient vanishes since the prefix agrees with the canonical mask up to power-saving error; for KL use softened pins as in the companion proof. The full-mask coefficient is the limit \(B(\infty)=\pi^2/12\). The KL comparison is the total correlation on the observed prime coordinates.

## Constructing a product with the correct probabilities of single marks

Let \(C\) denote the canonical mask through \(Y\). Under \(Q(\cdot\mid C)\) the only random visible bits correspond to primes \(Y<p\le tY\). Denote their unconditioned odds by \(\rho_p=1/(p-1)\), and their scaled jumps by \(s_p=Y\log(p/(p-1))\). The unseen independent tail is \(U=Y\sum_{p>tY}B_p\log(p/(p-1))\). Put \(b_Y=-Y\log(1-1/Y)\), and \(F(x)=\Pr(U<x)\). Its expectation satisfies \(\mathbb E U\ll_t1/H\), by the prime number theorem and partial summation. Write \(q\) for the visible law given \(C\) and the hit. For each visible subset \(S\),
\[
 q(S)=q(\varnothing)\biggl(\prod_{p\in S}\rho_p\biggr)g_S,\qquad
 g_S={F(b_Y-\sum_{p\in S}s_p)\over F(b_Y)}\in[0,1].
\]
Define a comparison product \(v\) by the singleton odds \(\rho_p g_{\{p\}}\); write \(g_p=g_{\{p\}}\). It matches every singleton-to-empty probability ratio of \(q\) exactly.

All \(g_p\) are bounded below by a fixed positive constant for large \(Y\). Indeed \(b_Y-s_p\ge-Y\log(1-Y^{-2})\ge1/Y\) since \(p\ge Y+1\). Having no marks in \((tY,Y^3]\) costs probability tending to \(1/3\) by Mertens. Independently the remaining scaled tail has mean \(O(Y^{-2})\) by summation over all integers. This proves the uniform lower bound. On compact scaled-jump regions separated from the threshold, \(g_S\) for one or two marks converges uniformly to one below it and is zero above it. This follows from the mean estimate and \(b_Y\to1\).

Write \(Z_q=1/q(\varnothing)\), \(Z_v=1/v(\varnothing)\). The total visible prior odds is \(O_t(1/H)\). Both partition sums start with the same terms at cardinalities zero and one; terms at cardinality at least three total \(O_t(H^{-3})\) in each. The ordinary PNT gives weak convergence of \(H\sum_{Y<p\le tY}\rho_p\,\delta_{s_p}\) to \(1_{[1/t,1]}ds/s\). The repeated-prime terms in the product measure have negligible mass since the maximal individual weight tends to zero even after multiplication by \(H\). Thus
\[
 H^2(Z_v-Z_q)=H^2\sum_{p<q'}\rho_p\rho_{q'}(g_pg_{q'}-g_{\{p,q'\}})+o(1)
 \longrightarrow
 B(t)=\tfrac12\iint_{[1/t,1]^2,\ s+u>1}{ds\,du\over su}.
\]
For rigor, first omit fixed neighborhoods of the single-coordinate endpoints and of \(s+u=1\). The convergence of each integrand there is uniform; the product-prime masses of the omitted neighborhoods become arbitrarily small by weak convergence and compactness for fixed \(t\). The same calculation applies with the absolute value or the positive part of the difference because its pointwise limit is a nonnegative indicator. In particular \(q(\varnothing)/v(\varnothing)=Z_v/Z_q=1+B(t)/H^2+o(H^{-2})\).

## Total variation and relative entropy

Use \(d_{\rm TV}(q,v)=\sum_S(v(S)-q(S))_+\). For large \(Y\) the cardinality-zero and singleton terms vanish because \(Z_v>Z_q\); \(B(t)>0\) for every \(t>1\). At cardinality two, the normalized positive-part sum has coefficient \(B(t)\) by the same bounded-integrand calculation. All higher terms contribute \(O_t(H^{-3})\). This proves the TV upper bound.

For KL, the normalizing constants give the term \(\log(Z_v/Z_q)=B(t)/H^2+o(H^{-2})\). The remaining term is \(\sum_S q(S)\log(g_S/\prod_{p\in S}g_p)\), with zero-mass sets omitted. The zero and singleton terms vanish. In the pair sum the factor \(g_S\log(g_S/(g_p g_{q'}))\) is uniformly bounded, using \(g_p\gg1\) and boundedness of \(x\log x\) on \([0,1]\). Its pointwise limit away from the threshold and endpoints is zero on both sides, with \(0\log0=0\). The pair contribution is \(o(H^{-2})\). For larger sets the positive contribution is at most a constant times \(\sum_{|S|\ge3}|S|\prod_{p\in S}\rho_p=O_t(H^{-3})\). This gives the required KL upper bound.

To restore the actual \(Q_t\), its noncanonical part has mass \(\eta\ll Y^{-(1-3\beta)/2}H^{3/2}\) by the cited worker proof. TV changes by at most \(\eta\). For KL take the comparison \(v\) on the visible tail and independently soften every pin through \(Y\) with error probability \(Y^{-3}\). Convexity of KL in the first argument bounds the error from the exceptional subprobability by its cross-entropy against this comparison. Each wrong pin or marked visible prime costs \(O_t(H)\), since \(g_p\gg1\), and the cost for all ordinary visible absences is \(O_t(1/H)\). The expected total of wrong pins and visible marks on the exceptional event under \(Q\) is \(O_t(H\eta+Y^{-7}/\Pr_\mu(E))\), by the same exponential rank tail through \(tY\) as in the companion proof. In this bound the unconditioned exponential moment is \(\le\exp((e-1)(1+\log(tY)))\); changing the fixed cutoff factor only changes constants. These costs, together with the softened canonical-prefix cost \(O(Y^{-2})\), are \(o(H^{-2})\).

For both lower bounds use the companion proof's disjoint incompatible occupied bins, now only inside \((1/t,1)\). First-order occupancies survive an \(O(H^{-2})\) TV or KL perturbation, and independent bins force the double integral displayed above. For \(a=1/t\ge1/2\) the entire square satisfies the pair condition up to its boundary. For \(a\le1/2\) the two removed strips cannot overlap on \(s+u>1\), so their total removed contribution after the symmetry factor is \(\int_0^a-\log(1-s)\,ds/s=\operatorname{Li}_2(a)\). This gives the two closed forms.

Run `node verify.cjs` for seven exact finite checks covering both regimes. The verifier enumerates the actual visible and hidden prime selections in a finite model, builds the comparison with singleton odds, verifies the exact zero/singleton ratios, and checks that the product mass on forbidden pairs is a lower bound for its TV error.
