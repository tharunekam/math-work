# Centered exponential moments and a zero-free origin disk in all dimensions

Write \(Y=(mn/k)C\) for the normalized exponential matching cost. There are absolute \(K,\delta,c>0\) such that for all board sizes \(m,n\ge k\ge1\),
\[
 E e^{t(Y-EY)}\le e^{Kkt^2}\qquad(|t|\le\delta,\ t\in\mathbb R).
\]
Combining this with the [quantitative cumulant bound](growing-traces-and-uniform-clt.md) proves complex nonvanishing for
\[
 |u|\le c\sqrt{\frac{\log k}{k\log\log k}}
\]
for every sufficiently large \(k\), uniformly in both dimensions. Here the physical transform is \(E\exp(uY)\). The origin disk grows by an unbounded factor compared with \(1/\sqrt{k}\); the unit disk of the conjecture remains open.

## Centering the queue reward

In the original death queue, stage \(i\) has \(s=m-i\) surviving horizon clocks, \(q\le i\) living particles and reward rate \(w_iq\), where
\[
 w_i=\frac{mn}{k(n-k+i)},\qquad w_k=m/k,\qquad w_i\le m/i.
\]
At positive total rate the next holding reward is \(\alpha E\), with \(E\) unit exponential, \(\alpha=w_i q/(s+q)\le1\). The winner type is independent of \(E\). When \(s>0\), the transition advances the stage with probability \(s/(s+q)\), or kills a particle otherwise. At \(s=0\) particles die until extinction.

If \(m\ge2k\), use the unmodified stopped reward \(Z=Y\). If \(k\le m<2k\), continue the particles surviving the last horizon to extinction at constant price \(w_k\), with no further arrivals, and call the extended reward \(Z\). When \(m=k\) the original already runs to extinction. In the extended tail each holding reward has scale \(w_k\le2\). The process has at most \(2k\) positive-rate events, since every horizon advances once and every particle dies at most once.

Put \(g=m-k\). The expected future reward from state \((i,q)\) is \(f_i(q)=A_iq+B_i\). Here
\[
 A_i=\frac{\sum_{j=i}^k w_j+g w_*}{s+1},\qquad
 w_*=\begin{cases}0&m\ge2k,\\w_k&m<2k.\end{cases}
\]
Indeed one tagged particle reaches stage \(j\) with probability \((m-j+1)/(s+1)\); its mean rewarded holding time there is \(1/(m-j+1)\). Its chance of crossing the final horizon is \(g/(s+1)\). All future births are independent of the initial population, and every finite stage advances eventually. Thus \(B_i=A_{i+1}+B_{i+1}\) for \(i<k\), and \(B_k=0\).

Let \(H_i=1+\log(k/i)\). Uniformly, \(A_i\le C H_i\) for an absolute \(C\). For \(m\ge2k\) use \(s+1\ge m/2\) and the harmonic sum. For \(m<2k,\ i\le k/2\) use \(s+1\ge k/2\), the same sum and \(w_k<2\). At \(m<2k,\ i>k/2\), \(A_i\) is an average of prices at most \(w_i<4\).

Set \(A_{k+1}=w_*\). At every horizon with \(s>0\),
\[
 A_i-A_{i+1}=(w_i-A_{i+1})/(s+1)\ge0,\qquad q(A_i-A_{i+1})\le2.
\]
In the unmodified large-\(m\) case use \(q w_i/(s+1)\le m/(s+1)\le2\). In the extended case \(A_{i+1}\ge w_k\), and
\(w_i-w_k=(m/k)(k-i)/(n-k+i)\). Since \(q\le i\), the result follows. The terminal horizon has no new birth: its continuation is \(w_*q\), giving the same difference formula below. At a final infinite horizon only deaths remain.

The martingale formed by accumulated reward plus expected reward to go starts at \(EZ\) and ends at \(Z\). At each ordinary event its centered increment is the sum of \(\alpha(E-1)\) and the centered choice of the next value of \(f\). The two are conditionally independent. The two possible next values differ by
\[
 f_{i+1}(q+1)-f_i(q-1)=A_i-q(A_i-A_{i+1})
\]
at nonterminal horizons. At the terminal finite horizon replace \(f_{k+1}(q+1)\) by \(w_*q\); the same formula holds. This range is bounded in absolute value by \(C' H_i\). For \(|t|\le1/4\), the centered exponential holding has conditional log-MGF at most \(4t^2\) (also for the tail scale at most two). The centered two-point choice has log-MGF at most \(t^2(C'H_i)^2/8\) by Hoeffding's lemma; when there is only one choice it costs zero.

Pathwise the sum of \(H_i^2\) over all events is \(O(k)\). Each stage advance is charged once to its stage. Charge each death to its distinct particle's birth stage \(j\le i\); then \(H_i\le H_j\). Treat the final tail as stage \(k\). The sum is at most \(2\sum_{i=1}^k(1+\log(k/i))^2\le 2k\int_0^1(1+\log(1/x))^2dx=10k\). Iterating the conditional exponential bound with its predictable compensation, padding with zero increments after absorption, yields \(E\exp(t(Z-EZ))\le\exp(C_1kt^2)\).

## Removing the physical terminal extension

It remains to remove the extension when \(1\le g=m-k<k\). In units of \(w_k\), write its reward as \(T\). Conditional on \(Q\) surviving particles, \(T\) is Gamma with shape \(Q\) and rate one (zero if \(Q=0\)), by exponential memorylessness. We show \(E e^{t(T-ET)}\le e^{C_2 kt^2}\) for \(|t|\le1/4\).

Represent independent stage horizons of rates \(m-1,m-2,\ldots,g\) as the successive spacings between the first \(k\) order statistics of \(m-1\) independent unit exponentials, beginning at time zero. After applying \(x\mapsto e^{-x}\), the cutoff \(V\) is the \(g\)-th ascending order statistic of \(m-1\) uniforms, so \(V\sim{\rm Beta}(g,k)\). The other \(k-1\) birth positions prior to the cutoff, as an unordered sample conditional on \(V=v\), are independent uniforms on \([v,1]\). A particle born at position \(a\) survives to \(v\) with probability \(v/a\), independently conditional on the birth positions and cutoff. The first particle is born at position 1. Since \(Q\) sums the survivor indicators without using their order,
\[
 Q\mid V=v\ \stackrel d=\ {\rm Bernoulli}(v)+{\rm Binomial}(k-1,h(v)),\qquad
 h(v)=-v\log(v)/(1-v),
\]
independently on the right. Thus \(M(v)=E[Q\mid V=v]=v+(k-1)h(v)\).

Write \(v=\sin^2\theta\). The derivative of \(h\) with respect to \(v\) is \((-\log v-1+v)/(1-v)^2\). For \(v\le1/2\), it is at most \(4\log(1/v)\); multiplication by \(2\sqrt{v(1-v)}\) gives an absolute bound. For \(v\ge1/2\) its numerator is \(\int_v^1(1/t-1)dt\le(1-v)^2/(2v)\). Consequently \(M(\sin^2\theta)\) is \(C_3 k\)-Lipschitz in \(\theta\).

The angle density on \((0,\pi/2)\) is proportional to \(e^{-J(\theta)}=\sin^{2g-1}\theta\cos^{2k-1}\theta\). It satisfies \(J''\ge 2m-2=:D\). For completeness, if \(\theta'\) is an independent copy, condition on the midpoint \(a=(\theta+\theta')/2\). The density of \(b=|\theta-\theta'|\) on its positive interval is proportional to \(e^{-J(a+b/2)-J(a-b/2)}\). Its ratio to \(e^{-Db^2/4}\) is nonincreasing, since \(J'(a+b/2)-J'(a-b/2)\ge Db\), and the ratio is zero beyond the interval. The single-crossing comparison of normalized densities bounds \(b\) in stochastic order by \(|N(0,2/D)|\). For any \(L_0\)-Lipschitz function \(F\) of the angle, Jensen, exchange symmetry and this comparison imply
\[
 E e^{t(F-EF)}\le E\cosh(t(F(\theta)-F(\theta')))\le e^{t^2 L_0^2/D}.
\]
In particular \(M(V)-EM(V)\) has log-MGF at most \(C_4kt^2\).
The independent Bernoulli variables give \(E[e^{t(Q-M(V))}\mid V]\le e^{kt^2/8}\). The centered Gamma holding gives \(E[e^{t(T-Q)}\mid Q]\le e^{kt^2}\) for \(|t|\le1/4\). Applying the two conditional inequalities proves the claimed bound for \(T-ET\).

Finally \(Y=Z-w_kT\) on the extended coupling. Cauchy–Schwarz with arguments \(2t\) and \(-2w_kt\) combines the two centered MGF bounds since \(w_k<2\). The argument gives an absolute admissible \(\delta=1/16\). For \(g=0\) or \(m\ge2k\) the direct estimate on \(Z=Y\) already applies.

## A tail estimate for the physical cost

Chernoff’s bound applied at both signs, with \(t=\min(x/(2Kk),\delta/2)\), gives
\[
 \Pr(|Y-EY|\ge x)\le 2\exp[-c_1\min(x^2/k,x)],\qquad x\ge0.
\]
The log-MGF estimate also extends to every real \(t<1\) as
\[
 \log E e^{t(Y-EY)}\le C k t^2/(1-\max(t,0)).
\]
For \(t\ge\delta\), use the pathwise Gamma domination from the preceding central-rectangle note: \(-2k\log(1-t)\le 2kt/(1-t)\le(2/\delta)kt^2/(1-t)\). For \(t\le-\delta\), use \(Y\ge0,\ EY\le2k\). On \(|t|\le\delta\) the centered estimate proved here applies.

## A complex disk

Use \(L=\log k,\ p=2\lfloor L/(2000\log L)\rfloor,\ U=(Y-EY)/\sigma\). The [growing-order calculation](central-complex-strip.md) gives \(\sigma^2\in[k/8,Vk]\) and \(|\kappa_j(U)|\le k^{-j/10}\) for \(3\le j\le p\). On \(|z|\le\sqrt p\) the true transform \(M_U\) is holomorphic and \(|M_U(z)|\le e^{8Kp}\), using the new real-tilt bound. For \(P(z)=z^2/2+\sum_{j=3}^p\kappa_j(U)z^j/j!\), the higher-order sum is uniformly \(o(1)\) on this disk. The Taylor coefficients of \(M_U\) and \(\exp P\) agree through degree \(p\). Therefore for \(|z|\le\eta\sqrt p\) their difference is at most
\[
 (e^{8Kp}+e^{p/2+1})\eta^{p+1}/(1-\eta).
\]
Choose any fixed positive \(\eta<\exp[-(8K+4)]\). This error is \(o(e^{-p})\), whereas \(|\exp P(z)|\ge\exp(-\eta^2p/2-1)\). Hence \(M_U\) has no zero there for large \(k\). Restoring the mean and using \(\sigma^2\le Vk\) yields the asserted uniform disk for the original transform. This proof establishes neither an all-rank unit-disk certificate nor a formal Lean check of these new concentration estimates.
