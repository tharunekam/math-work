# Directed information between two spatial scales on a common Euler prefix

Let \(Z=\sum_p B_p w_p\), \(w_p=\log(p/(p-1))\), for independent Bernoulli prime bits with success probabilities \(1/p\). Assume that its CDF has finite positive derivative \(d\) at the fixed interior point \(y\). Fix \(30/43<a<t<s\le1\). Put \(P=e^{aL}\), \(h_u=e^{-uL}\), \(S_P=\sum_{p\le P}B_pw_p\), and \(g=y-S_P\). Write \(Q_u\) for the law of the **same bits through \(P\)** conditional on \(h_u\le y-Z\le2h_u\).

For each fixed compact interval \(J=[b,c]\subset(1,2)\), with \(b<c\), one has
\[
 Q_t(g/h_t\in J)\to(a/t)(c-b),\qquad
 LQ_s(g/h_t\in J)\to(a/t^2)\log(c/b).
\]
Moreover, on every ordinary prefix whose \(g/h_t\) belongs to \(J\), uniformly,
\[
 {Q_t(\text{prefix})\over Q_s(\text{prefix})}
       =(1+o(1))\,tL\,g/h_t .
\]
In particular \(\liminf D(Q_t\Vert Q_s)/\log L\ge a/t\), whereas \(D(Q_s\Vert Q_t)=+\infty\) for all sufficiently large \(L\). These assertions concern observed prefix distributions even though both observations arise from the same ordinary infinite product law. The initial derivative hypothesis remains open.

## Ordinary prefix intensity at a prescribed finer spatial scale

Let \(\mu_P\) be the unconditioned prefix law, \(T=e^{tL}\), and \(A\) the absence of all marks in \((P,T]\). For every fixed nondegenerate bounded interval \(K\) of positive reals,
\[
 h_t^{-1}\mu_P(g/h_t\in K)\to d\,|K|.
\]
Indeed the prior probability of \(A\) tends to \(a/t\), by Mertens. Under the full hit \(y-Z\in h_tK\), the conditional probability of \(A\) also tends to \(a/t\), by the previously proved upper-band Poisson law at physical scale \(T\) (the lower exponent \(a/t>30/43\)). The worker's full/finite hit comparison in 896af4dc14af253ccfde61751773fd15936ba237 changes the joint prior probability of the hit and \(A\) by \(o(h_t)\) when \(Z\) is replaced by the prefix through \(T\). On \(A\) this prefix equals \(S_P\), independently of \(A\). Divide the resulting expression by \(\Pr(A)\) and use differentiability at \(y\). The conclusion also gives vague convergence on compact positive intervals, by interval approximation.

## Conditional likelihoods

The remaining prior tail \(U=\sum_{p>P}B_pw_p\) is independent of the observed prefix. For \(g/h_t\in J\), the coarse hit asks \(U\le g-h_t\); the other endpoint is negative. Uniformly there,
\[
 \Pr(U\le g-h_t)\to a/t .
\]
For any fixed positive multiple \(v h_t\), this cutoff requires no marks from \(P\) through a constant multiple of \(T\). Conversely omit marks through a sufficiently large fixed multiple of \(T\); the remaining mean tail is \(O(h_t/L)\). Mertens gives the same limit in both bounds. Monotonicity gives the uniform version on compact intervals of \(v>0\).

For the finer hit, put \(X=\lfloor1/(3g)\rfloor\). Any selected prime in \((P,X]\) already contributes more than \(g\), so all these bits must vanish. Their prior absence probability tends uniformly to \(a/t\). The scaled tail beyond \(X\) must fall into \([X(g-2h_s),X(g-h_s)]\), based near \(1/3\) with width \(Xh_s\). The original one-jump local estimate in c2c0dc3fb3b8278760133f0ec46ab78d59b5a577 applies uniformly: choose \(s/t-1<\alpha<13/30\), so \(Xh_s\ge X^{-\alpha}\) eventually. Its interior jump density is \(1/z\) and \(\log X=tL+O(1)\). Consequently
\[
 \Pr(g-2h_s\le U\le g-h_s)=(1+o(1))\,{a h_s\over t^2 Lg}.
\]
These estimates use fixed exponents. The same uniformity holds over \(s\) in a compact subinterval of \((t,1]\) since the exponent inequalities have slack. The precise floor in \(X\) changes the center of the scaled interval by \(O(g)\), and the local estimate is uniform in the center near \(1/3\).

The conditional likelihoods relative to \(\mu_P\) are the corresponding tail probabilities divided by the full-hit probabilities \(\sim d h_t,d h_s\). Their ratio proves the stated pointwise formula. Integration against the ordinary prefix intensity from the preceding section gives both mass limits, including the logarithmic integral for the finer experiment.

## Directed divergence

Binary data processing on \(g/h_t\in[1+\epsilon,2-\epsilon]\) gives the lower limit \((a/t)(1-2\epsilon)\) for the divergence divided by \(\log L\), since the finer probability is asymptotic to a strictly positive constant divided by \(L\). Send \(\epsilon\) to zero. The same lower bound holds if the finer comparison is any probability mixture of \(Q_s\) over a fixed compact subset of \((t,1]\), even when the mixing law depends on \(L\), by the uniform estimate above.

For the reverse direction the coarse law gives zero probability to \(g<h_t\), since the unobserved tail is nonnegative. Apply the first prefix-intensity calculation at exponent \(s\) and the coarse-tail calculation with \(t\) replaced by \(s\). Under \(Q_s\), the event \(g/h_s\in[5/4,7/4]\) has limiting probability \(a/(2s)>0\), and it is contained in \(g<h_t\) eventually. This proves infinite reverse divergence for sufficiently large \(L\).

Run `node verify.cjs` for four finite rational-window controls. They enumerate all full masks at the displayed cutoffs, project both observations to the same bits and check the exact support asymmetry. The proof of the limiting constants uses the ordinary infinite Euler law and its cited prior estimates.
