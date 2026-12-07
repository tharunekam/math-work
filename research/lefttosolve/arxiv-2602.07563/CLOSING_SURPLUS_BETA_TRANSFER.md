# A beta-integral transfer for a closing positive surplus

This lemma isolates the scalar cutoff in the variable-price queue. Suppose an exact transform, up to nonzero factors, is
\[
 I=\int_0^1 q^{\lambda g-1}(1-q)^{b-1} Z(q)\,dq ,
\]
where $g,b$ are positive integers, $b\ge c k$ and $g/b\to0$. Consider any such sequence with perturbation size $\epsilon\to0$, $\lambda=1+O(\epsilon)$ and $b\to\infty$. Assume the following estimates hold with constants independent of the sequence.

1. There are fixed $q_0,\theta>0$, $0<q_0<1$, and $Z_0\ne0$ such that $Z(q)/Z_0=e^{H(q)}$ on $0<|q|<q_0,\ |\arg q|<\theta$, with $H$ holomorphic there and $|H(q)|\le Ck\epsilon |q|$.
2. On the remainder of the real contour, $q_0/2\le q\le1$, $|Z(q)/Z_0|\le e^{Ck\epsilon}$, with the same values on its overlap with the sector. Measurability there suffices.

Then $I\ne0$ for all sufficiently far terms of the sequence. A sectorial logarithmic derivative bound $|(\log Z)'|\le Ck\epsilon$ and common radial limit $Z_0$ yield the first condition. No power series at $q=0$ is needed. These are hypotheses on the physical integrand that have to be verified for any proposed application.

## Bounded $g$

By passing to a subsequence take $g$ constant; set $\delta=g/b$ and $q=\delta w$. Divide $I$ by $Z_0\delta^{\lambda g}$ using the real logarithm of $\delta$. On bounded positive $w$ the resulting integrand tends to $w^{g-1}e^{-gw}$. Up to $q_0/2$ its modulus is bounded for large $b$ by a constant times $(w^{g/2-1}+w^{2g-1})e^{-gw/2}$ since $|H(\delta w)|\le C(g/c)\epsilon w$ and $(1-\delta w)^{b-1}\le e^{-(1-1/b)gw}$. On the omitted real tail the integral before normalization is $O(|Z_0|\exp(-c_1 b))$; the scale factor costs only $e^{O(g\log(b/g))}$. Dominated convergence gives the strictly positive limit $\Gamma(g)g^{-g}$.

## Growing $g$

Take $g\to\infty$. Reduce the sector angle below $\pi/8$ and choose a fixed real $Q\in(0,q_0)$, for example $\min(q_0/2,1/16)$. The bound on the real tail $Q\le q\le1$ still follows from the two hypotheses, because on $[Q,q_0/2]$ the sector bound is stronger. After the same rescaling the phase on compact subsets of the positive sector is
\[
 \phi(w)=\lambda\log w+\frac{b-1}{g}\log(1-\delta w)
                +\frac{1}{g}H(\delta w),\qquad dq/q=dw/w .
\]
It converges locally uniformly, together with its first three derivatives by Cauchy's formula, to $\log w-w$. On a fixed small disk about 1 there is consequently a unique simple stationary point $w_*=1+o(1)$ (Rouché on the derivative). In particular $w_*^2\phi''(w_*)\to-1$.

Rotate the segment from 0 to $Q$ to the ray in direction $w_*$, joining at radius $Q$ by a circular arc. Cauchy's theorem on a truncated sector applies since the integral on the inner short arc tends to zero for each fixed $g$, by $\Re\lambda>0$ and the bound on $H$. The connecting arc contributes $O(|Z_0|e^{-c_2 b})$: uniformly there $\log|1-q|\le-c_3 Q$, and the factors from $q^{\lambda g-1}$ and $H$ are at most $e^{O(g)+O(k\epsilon)}$ times a fixed constant. These errors and the real tail are negligible relative to $|Z_0\delta^{\lambda g}e^{g\phi(w_*)}|/\sqrt g$ because $g\log(b/g)=o(b)$ and $\phi(w_*)\to-1$.

Parameterize the straight part by $w=t w_*$, $t>0$. On a fixed interval around $t=1$ the first derivative vanishes at 1 and the real second derivative stays strictly negative. A third-derivative bound there gives the usual one-dimensional Gaussian asymptotic by $t=1+s/\sqrt g$ and dominated convergence; the amplitude is $dt/t$. Compact intervals separated from 1 have a strictly smaller real phase by uniform convergence to $\log t-t$. For $0<t<t_0$ the real phase is at most $(\Re\lambda)\log t+C$ uniformly. Choose $t_0$ small and integrate the power bound with $dt/t$. For $M\le t\le Q/(\delta |w_*|)$, $\log|1-\delta t w_*|\le-c_4\delta t$ by the small choice of $Q$ and the direction of $w_*$. The perturbation is bounded by $C\epsilon t/c$ after division by $g$, so the real phase is at most $2\log t-c_5 t+C$. Choosing $M$ fixed sufficiently large makes this tail exponentially negligible after integration. All constants here can be fixed independent of $g$. Consequently
\[
 I=Z_0\,\delta^{\lambda g} e^{g\phi(w_*)}
 \sqrt{\frac{2\pi}{-g\,w_*^2\phi''(w_*)}}(1+o(1))
\]
on the branch of the square root near the positive real value for the Gaussian. The leading factors are nonzero. The bounded and growing $g$ alternatives preclude any infinite subsequence of zeros.

## What the transfer would establish for the matching problem

In a putative counterexample sequence to an absolute physical origin disk take $u\to0$. The [finite-horizon theorem](FINITE_HORIZON_INVERSE_LOG_DISK.md) excludes a longer dimension at least $(1+\eta)k$ for any fixed $\eta>0$ on a subsequence. The [saturated theorem](FINITE_HORIZON_LOG_TRANSPORT.md) excludes zero surplus on either side. Thus both dimensions approach $k$, with strictly positive integer surpluses, and $k\to\infty$. A suffix with $b\ge ck$ and horizon surplus $g=m-k$ has precisely $g/b\to0$. If an exact physical cutoff expansion for that suffix supplies both hypotheses including its earlier prefix, the lemma contradicts all remaining counterexamples. Bounded favorable values on the positive real $q$ axis alone do not supply the required sectorial control in the growing-$g$ case.
