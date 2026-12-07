# Uniformly shifted smooth prefixes and the individual-prime test at three quarters

Let \(H\to\infty,\ h=1/H\), and use the independent ordinary marks \(\Pr(B_p=1)=1/p\). Put \(Y=\sum B_p\log(p/(p-1))\), \(X=e^{-Y}\), \(Y_t=\sum_{p\le H^t}B_p\log(p/(p-1))\), and \(X_t=e^{-Y_t}\). Suppose the CDF of \(Y\) has finite positive derivative \(D\) at \(y\). Fix \(t,e>0\), \(C<\infty\), and a bounded interval \(I\) of positive length. Then for some \(c>0\)
\[
 \liminf_{H\to\infty}\ \inf_{|s|\le C H^{-e}}
 H\,\Pr(Y_t\in y+s+I/H)\ \ge\ cD|I|.                                \tag{1}
\]

In fact choose \(0<a<b<\min(1,t,e)\) with \(b/a<1.1\). Write \(N\) for the number of selected primes in \([H^a,H^b]\), \(\lambda=\log(b/a)\). There is a fixed \(K=K(a,b)\) for which, uniformly over those same shifts,
\[
 H\Pr(Y_t\in y+s+I/H,\ N\ge K)
   \longrightarrow D|I|\Pr(\operatorname{Pois}(\lambda)\ge K).          \tag{2}
\]
The same conclusions hold for \(X_t\) around \(x=e^{-y}\) with derivative \(d=D/x\), by changing coordinates. In that change use \(-\log(x+s)\) as the translated centre exactly; the interval width after multiplying by \(H\) tends uniformly to \(|I|/x\). No rate for the derivative is assumed.

## Why the displaced windows and the finite prefix are allowed

This is a uniform variation of the W28 proof in high-factorial-all-cutoff-tangents.md, using the classical prime exponential estimate in prime-reciprocal-exponential-sum.md. We specify where uniformity enters, since ordinary differentiation at \(y\) by itself only gives the full-window mass at shifts \(O(h)\).

For \(j\ge K\) insert \(j\) labelled low primes in dyads \(Q_i\) from \([H^a,H^b]\), \(Q=\min_i Q_i\). The cited many-prime Fourier estimate, after normalizing the product of dyadic odds, gives a fine-hit density at scale \(1/Q\) which is uniformly \(o(1)\)-close to a compactly supported, uniformly bounded and uniformly Lipschitz model density of integral one. The approximation holds uniformly in its real translate. Merging repeated labels changes individual jumps by positive bounded integral multiplicities; with sufficiently many distinct labels the same kernel applies. If too few remain, the extra reciprocal factors are \(o(h)\) even with the hit dropped. Restoring the missing zero bits is covered by the corresponding additional odds and doubled label. These are the estimates of the cited factorial-moment proof and do not involve the fine centre.

The test now integrates the model density translated by \(Qs\), bounded uniformly (indeed \(Qs=o(1)\)). On its fixed compact support \(Q\Pr(Q(y-Y)\in\cdot)\) is bounded and converges against these equicontinuous tests to \(D\) times Lebesgue measure. Replacing \(Y\) by \(Y_t\) costs \(o(1)\) after multiplying by \(Q\): all bits up to \(Q/2\) are retained because \(b<t\), and the uniform late-tail comparison applies to any uniformly bounded compactly supported Lipschitz test, including the translate. This proves, for each \(j\ge K\), uniformly in \(|s|\le C H^{-e}\),
\[
 H\,\mathbb E[{\bf1}_{Y_t\in y+s+I/H}(N)_j]\longrightarrow D|I|\lambda^j .
\]
Sandwich sharp fine intervals by fixed smooth profiles. These estimates require no a priori bound on the total fine-hit mass at the shifted centres; that mass can be much larger than \(h\).

For clarity, take any sequence of allowed shifts and normalize the measure biased by \((N)_K\) on the hit by its own mass. All its factorial moments converge by the displayed limits and the falling-factorial product identity; the limiting law is \(K+\operatorname{Pois}(\lambda)\), which is moment determinate. After undoing the bias with the bounded function \(1/(N)_K\) on \(N\ge K\), this yields (2). The arbitrary-sequence argument gives uniformity. Dropping \(N\ge K\) gives (1). This use of the high-count sector avoids estimating the full mass at translated centres. All constants may deteriorate when \(e\) or \(t\) decreases; these exponents must be fixed.

## One arithmetic inequality for each individual integer

Set \(x=3/4,\ U=\sqrt H,\ 0<t<1/2\). Let \(u=\prod_{p\le H^t}p^{B_p}\), \(K_u=4\varphi(u)-3u\), and define, for each integer \(U\le v\le5U/4\),
\[
 A_H(v)=\Pr\{0\le4H(vK_u-4\varphi(u))\le uv\}.                       \tag{3}
\]
For a prime \(v\), all prime factors of the residual \(u\) are strictly smaller than \(v\) for large \(H\). The test is exactly
\[
 3/4\ \le\ {\varphi(uv)\over uv}\ \le\ 3/4+1/(16H).
\]
For any integer \(v\), including a composite one, (3) still means \(X_t(1-1/v)\) satisfies that fine window. Its centre in the \(X_t\) coordinate is \(xv/(v-1)=x+O(H^{-1/2})\); its width is \(v/(16H(v-1))\). In (2) choose any fixed \(a,b\) below \(\min(t,1/2)\), and let \(p_A=\Pr(\operatorname{Pois}(\lambda)\ge K)>0\). Consequently
\[
 \liminf_H\ H\min_{U\le v\le5U/4} A_H(v)\ \ge\ {d\,p_A\over16} >0.  \tag{4}
\]
With \(N\ge K\) imposed in (3), \(H A_{H,\ge K}(v)\to dp_A/16\) uniformly in every single \(v\). There is no bridge requirement and no unscanned higher-prime mark in the residual denominator. A proof that the minimum tends to zero along a subsequence, even when restricted to prime \(v\), rules out a finite positive derivative at \(3/4\). The existing unconditional all-power-cutoff-window-mass.md lower limit at compactly varying centres shows \(H A_H(v)\gg(\log H)^{-C_t}\) for all large \(H\). In particular eventual nonemptiness alone is already known.

Each accepted \(u\) belongs to a unique integer bin \(v=\lceil4\varphi(u)/K_u\rceil\). Indeed (3) implies \(K_u>0\), \(\varphi(u)/u>3/4\), and \(0\le v-4\varphi(u)/K_u\le v^2/(12H)<1\). This allows one exact enumeration to check all the bins. With \(t=1/4\), the attached JS and JSON give finite exact computations. At \(U=8192,16384,20000,24576\) the counts of empty prime bins are respectively \(225/226,349/412,230/500,98/589\). At \(U=28672\) all 684 prime bins are populated; the minimum of \(HA_H(v)\) is approximately \(1.437\cdot10^{-24}\), at \(v=34499\). At \(U=32768\) all 776 are populated; the minimum is approximately \(5.798\cdot10^{-18}\), at \(v=38329\). Every quoted minimum is stored as an exact integer numerator and denominator. The finite observations do not prove a subsequence tending to zero or determine the derivative.

## Scope of published results checked

Toulmonde, Acta Arith. 121 (2006), Theorem 1, restricts its local asymptotic to the attained set \(\mathcal A(\epsilon)=\{\varphi(n)/n:n\le\epsilon^{-1/8}\}\). Its accompanying error \(O(\exp[-\tfrac15\sqrt{\log(1/\epsilon)\log\log(1/\epsilon)}])\) is larger than \(\epsilon\). Tenenbaum–Toulmonde, Funct. Approx. 35 (2006), §1.1, explicitly records the same restriction and describes the large local irregularities. Tenenbaum's Theorem 1 in *A note on the distribution of some additive functions* (2012) concerns the attained additive values \(z\in f(\mathbb N)\) for the ordinary law and a separately specified attained set for shifted primes. These pointwise claims do not classify \(3/4\) or other interior nonattained rationals. At \(3/4\) nonattainment follows also because the reduced denominator of a finite squarefree Euler product is squarefree. The search did not uncover a published general zero/infinite-density theorem at the remaining rationals.

Sources:
* https://doi.org/10.4064/aa121-4-6
* https://doi.org/10.7169/facm/1229442631
* https://www.mathnet.ru/php/getFT.phtml?jrnid=tm&option_lang=eng&paperid=3365&what=fullt
