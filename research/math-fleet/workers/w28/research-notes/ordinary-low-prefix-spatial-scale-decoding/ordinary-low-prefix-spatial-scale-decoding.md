# How accurately the complete low-prime mask determines the spatial observation radius

Let the ordinary prime bits be independent, \(\Pr(B_p=1)=1/p\), \(S=\sum_p B_pw(p)\), \(w(p)=\log(p/(p-1))\), and fix \(y>0\). Suppose the CDF of \(S\) has a finite strictly positive derivative \(d\) at \(y\). For the totient ratio \(x=e^{-y}\), \(d=xF'(x)\) at a two-sided differentiability point. Put \(c=30/43\), fix \(c<a<1\), let \(L\to\infty\), and set the common prefix cutoff \(P=e^{aL}\). At an unknown relative time \(t\in[a,1]\) condition on the true shell
\[
 E_{t,L}=\{e^{-tL}\le y-S\le2e^{-tL}\}.
\]
Let \(Q_{t,L}\) be the resulting law of **all** bits through \(P\), and \(O_P\) their unconditioned joint law. The same data space and the same estimator are used at every \(t\).

**Results.** Write \(z=y-S_{\le P}\) and \(v=L^{-1}\log(1/z)\) for \(z>0\). On \(E_{t,L}\), \(z>0\) always. For every fixed \(\delta>0\), uniformly in \(t\in[a,1]\) and every pattern \(m\) with \(a+\delta\le v\le t-\delta\),
\[
 \frac{dQ_{t,L}}{dO_P}(m)=(1+o(1))\frac{aL}{d\,z(\log(1/z))^2}. \tag{1}
\]
On this range the normalized likelihood of the entire pattern loses its dependence on the finer scale \(t\). The corresponding *unnormalized* formula with \(e^{-tL}\) in place of \(1/d\) for \(\Pr(E_{t,L}\mid m)\) holds for every \(y\), without differentiability.

If \(t_L\to t\in[a,1]\), the distribution of \(v\) under \(Q_{t_L,L}\) tends to that of \(\min(t,U)\), with \(\Pr(U>s)=a/s\) for \(s\ge a\). In particular the mass at \(t\) is \(a/t\). For distinct fixed \(t,s\in[a,1]\),
\[
      \|Q_{t,L}-Q_{s,L}\|_{\rm TV}\longrightarrow a/\min(t,s). \tag{2}
\]

For a bounded probability density \(\pi\) on \([a,1]\), let \(B_L(\epsilon)\) be the supremum, over estimators \(\widehat t\) from these bits (randomization allowed), of the \(\pi(t)dt\)-average success probability \(\Pr(|\widehat t/t-1|<\epsilon)\). Let \(M_L(\epsilon)\) use worst-case success (infimum over \(t\)) in place of this average. In the iterated limits \(L\to\infty\), then \(\epsilon\downarrow0\), the limits of the upper and lower envelopes both equal
\[
        B_*=\int_a^1(a/t)\pi(t)\,dt,\qquad M_*=a. \tag{3}
\]
The explicit estimator clips \(v\) to \([a,1]\), assigning any value when \(z\le0\). For every \(a>30/43\) the sharp minimax error in this experiment equals \(1-a\). Sending \(a\downarrow30/43\) afterwards gives \(13/43\). The theorem makes no endpoint assertion at exactly \(a=30/43\). It concerns arbitrarily fine **relative scale accuracy**. It does not claim total-variation equivalence to an experiment with an exact real-valued atom at its unknown continuum parameter.

## Arithmetic of the common likelihood

Given the complete prefix, \(S-S_{\le P}=W_P\) has the independent post-\(P\) law. Set \(h=e^{-tL}\), \(q=\lfloor1/(3z)\rfloor\). In the strip of (1), \(q>P\), \(qz\to1/3\), and any selected \(P<p\le q\) contributes more than \(z\). With \(V(T)=\prod_{p\le T}(1-1/p)\), the likelihood before normalization is exactly
\[
       \frac{V(q)}{V(P)}
       \Pr(qz-2qh\le qW_q\le qz-qh).
\]
The first noninteger layer of euler-tail-integer-layers.md (W28 blob c2c0dc3fb3b8278760133f0ec46ab78d59b5a577, Theorem (1), \(k=1\)) applies. Its width \(qh\to0\) uniformly by the upper strip margin. Choose \(1/a-1<\alpha<13/30\); then \(qh\ge q^{-\alpha}\) eventually by the lower strip margin. The starting ordinate stays in a compact subset of \((0,1)\), and the layer density is \(1/u\) there. Mertens and the tail theorem give \((1+o(1))h\log P/[z(\log(1/z))^2]\) uniformly. Finally \(\Pr(E_{t,L})\sim dh\) uniformly since \(t\ge a\). This proves (1) and its unconditional version.

For the distribution of \(v\), observe exactly \(z=y-S+W_P\) on the shell. Let \(u_*\) be \(L^{-1}\log p\) for the first selected prime in \((P,e^{tL}]\), and \(+\infty\) if none. Then
\[
                    v=\min(t,u_*)+o_{Q_{t,L}}(1)
\]
uniformly in \(t\). Indeed the lower bound on \(z\) is \(\max(h,e^{-u_*L})\). With probability \(1-o(1)\) conditionally, the number of all selected primes through \(e^{4L}\) is at most \(4L\): the ordinary expectation of \(2^N\) is \(O(L)\), while the conditioning costs at most \(O(e^L)\). The remaining tail above \(e^{4L}\) has mean \(O(e^{-4L}/L)\), so exceeds \(e^{-2L}\) with conditional probability \(o(1)\). On this event \(z\le C L\max(h,e^{-u_*L})\). The difference of exponents is \(O(\log L/L)\).

The ordinary conditional prime-process theorem (conditional-poisson-marks.md, e342fdcc071b376ce7fb7de46fe0d52f93bb8415) gives void probability \(a/s\) in exponent intervals \((a,s]\) for any \(a<s<t\); its exponents normalized by \(tL\) are divided by \(t\). In the triangular case \(t_L\to t\), the boundaries move to these same limits, and continuous Poisson intensity permits fixed-boundary sandwiches. The crude bound gives \(v\le t_L\) and \(v\ge a-o_{\Pr}(1)\), including the case \(t=a\). This proves the asserted censored Pareto law.

For distinct \(t<s\), on \(a+\delta<v<t-\delta\) the two densities in (1) differ by a multiplicative \(1+o(1)\). Their shared mass therefore tends, on exhaustion, to \(1-a/t\). Conversely, an arbitrarily small neighborhood of \(v=t\) has limiting \(Q_{t,L}\)-mass at least \(a/t\), while its \(Q_{s,L}\)-mass tends to zero as the neighborhood shrinks; for \(t=a\) the second law has no atom at \(a\). These two bounds give (2).

## Estimation and a weighted center test

The clipped-gap estimator succeeds with limiting lower probability at least \(a/t\) for every fixed positive tolerance, by the atom in the limit law. The corresponding lower bound is uniform in the minimax sense by compactness and the same triangular limit for any sequence of near-worst parameters. Integration gives the Bayes lower bound.

Fix \(\delta>0\). In the common strip of (1), the measure with density \(K(m)=aL/[d z(\log(1/z))^2]\) relative to \(O_P\), restricted to \(a+\delta\le v\le1-\delta\), has total mass at most \(1+o(1)\) by using \(t=1\). For a fixed estimator output the parameter times at which it is within relative tolerance \(\epsilon<1/2\) form an interval of length \(O(\epsilon)\) inside \([a,1]\). Fubini with (1) bounds its average success on the common strip by \(O(\epsilon\|\pi\|_\infty)+o(1)\), uniformly over all estimators. The complement of the strip has asymptotic prior-averaged mass tending to \(\int(a/t)\pi(t)dt\) as \(\delta\downarrow0\), by the limiting law, bounded convergence, and exclusion of the finitely many possible boundary coincidences. This proves the Bayes upper bound. Take a bounded prior concentrated just below 1, apply the Bayes upper bound first, and then shrink its support to 1. This gives the minimax upper bound in (3).

For any \(a<u<w<1\), a finite computable consequence at a proposed ordinate is
\[
 aL V(P)\!\!\sum_{\substack{m\mid\prod_{p\le P}p\\ u<v(m)<w}}
       \frac{1}{\varphi(m)z(m)(\log(1/z(m)))^2}
       \ \longrightarrow\ d\,a(1/u-1/w).
\]
It follows by integrating (1) at \(t=1\) over that strip. At a rational \(x=A/B\) in lowest terms, \(z(m)=\log[B\varphi(m)/(Am)]>0\) there. Thus \(\varphi(m)z(m)=(1+o(1))[B\varphi(m)-Am]/B\), uniformly. The reciprocal-defect sum over this strip can therefore accumulate through many large labels even when each individual directional approximation constant diverges. This formula is a use of earlier W28 prefix and defect identities, not a contradiction from their formal summation.

## Scope

The scalar fixed-power prefix tangents, conditional exponent process and cross-accuracy marked deletion originate in the cited W28 papers and cross-accuracy-palm-reset-model.md (653c6b006466d448cd5cd9f35aad55d5a40859fe). Equation (1) uses independence of the true unobserved tail and its local Euler layer. The present sharp decision experiment compares complete lower-coordinate marginals at different scales and quantifies precisely what any rank, height or spatial-gap decoder can achieve. It supplies a fixed-center necessary test and leaves the original positive-derivative assertion open.

The accompanying node verify.cjs replay checks the exact limiting finite-grid overlaps and compares direct Euler-mask shell counts to the exact prefix/tail likelihood calculation on four rational finite examples.
