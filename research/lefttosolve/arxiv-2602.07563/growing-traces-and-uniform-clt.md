# A growing range of positive power traces and a Gaussian limit in all dimensions

Use the general original-queue cumulant proof in all-dimensions-fixed-order-traces.md, SHA-256 7fb7bec67947dec532a4a14976793ae08be03504a02b31b06e092666f4cf3aac. Write \(R=mn/k\) and \(Y=RC\), where \(C\) is the size-\(k\) matching cost of the independent unit-rate exponential board.

The estimates can be arranged so that, for every integer \(r\ge1\),
$$
 |\kappa_r(Y)|\le k[1000(r+1)]^{20r^2}\qquad(m,n\ge k).
 \tag{1}
$$
Consequently for any fixed \(0<c<1/\sqrt{10}\), and all sufficiently large \(k\), *all* numerator traces of orders
$$
 1\le r\le c\sqrt{\frac{\log k}{\log\log k}}
$$
are positive throughout \(m,n\ge k\). This does not reach the all-power criterion for an individual matrix.

The same fixed-order argument also gives convergence of every standardized moment to its Gaussian value and convergence in distribution to the standard normal, along every sequence \(m,n\ge k\to\infty\). The square exponential-cost central limit theorem was already credited to Mordant in Wästlund's [September 2026 Lund lecture announcement](https://www.maths.lu.se/kalendarium/?evenemang=workshop-complexity-problems-theoretical-computer-science-neural-networks-clt), which also announced Wästlund's alternative proof. The present argument derives the displayed all-rectangle consequence. Priority for that broader statement has not been established.

## Uniform constants in the tagged argument

Retain the notation of the general proof. In its factorial-moment comparison for \(p\) designated other particles, the previous \(e^{p^2}\) factor can be replaced by \(p!\). Indeed
$$
 f_a(e)=\frac{(1+1/a)^e}{1+e/a}
$$
is nondecreasing in nonnegative integer \(e\), since \(f_a(e+1)/f_a(e)=1+e/[a(a+e+1)]\). All factors are at least one. The relevant \(a=t+c\) form a subset of the positive integers, and \(0\le e\le p\), so the overall ratio is at most
$$
 \prod_{a=1}^{\infty} f_a(p)
 =\lim_{N\to\infty}\frac{(N+1)^p p! N!}{(N+p)!}=p!.
$$
This covers unconditional and tagged-survival laws. Thus the constant \(J_p\) in the general proof can be chosen as \(p! D_p 7^p\), with \(J_0=1\) and \(J_p\le[14(p+1)^2]^p\) for \(p\ge1\). Indeed \(D_p\le2^p\sum_{i=0}^p\binom pi p^i=[2(p+1)]^p\), since the Bell number counting all partitions of at most \(p\) labels of size \(i\) is at most \(p^i\).

In the source and gradient bounds take \(a_r=2r-2,\ b_r=r\). The base case is unchanged. For each order \(j<r\) a pending-death difference is bounded by \(G_j H^{2j-1}(1+y)^{j-1}\), and the deterministic stage-departure difference by \((A_j+G_j)H^{2j-1}(1+y)^j\) from the drift identity. A partition of the \(r\) indices into \(p\ge2\) blocks therefore contributes harmonic power \(2r-p\le2r-2\). For the stage term the \(1+y\) power is \(r\); for the pending term it is \(r-p+1\le r\) after including the normalized intensity \(q/s\). This closes the induction with the stated linear exponents.

Put \(M_r=\max(1,A_r,G_r)\) and \(X_r=1000(r+1)\). The interpolation and kernel estimate give \(M_r\le L_r\max(1,A_r)\) with
$$
 L_r=1+(r-1)!+E_{r,r}J_{r-1}U_{r-1}\le X_r^{6r}.
$$
For explicit elementary bounds, \(E_{r,r}\le[8(r+2)^2]^r\le X_r^{2r}\), \(J_{r-1}\le X_r^{2r}\), and \(U_p\le4e\,p!+4\cdot2^p\le16[2(p+1)]^p\), hence \(U_{r-1}\le X_r^r\). The first bound on the integral defining \(U_p\) uses \(\int_0^1(1+\log(1/x))^p dx\le e\,p!\).

For \(r\ge2\), the two jump types and the Bell sum therefore give
$$
 M_r\le X_r^{8r}
 \max_{\substack{\pi\in\mathcal P([r])\\|\pi|\ge2}}
 \prod_{D\in\pi} M_{|D|}.
$$
Here \(2^{r+1}\operatorname{Bell}(r)\le X_r^{2r}\) absorbs each factor two in the stage differences and the two jump types. At \(r=1\) the exact base constants give \(M_1\le X_1^8\). Each partition into at least two parts satisfies \(\sum_{D\in\pi}|D|^2\le(r-1)^2+1\). As \(r^2-[(r-1)^2+1]=2r-2\ge r\) for \(r\ge2\), induction now gives \(M_r\le X_r^{8r^2}\).

In the final occupation bound the two endpoint powers have degrees \(2r-2\) and \(r\). Their product averaged over the \(k\) stages is at most
$$
 \big[I_{4r-4}(2)\,I_{2r}(1+\log2)\big]^{1/2},\qquad
 I_b(c)=\int_0^1(c+\log(1/x))^b dx\le e^c b!
$$
by Cauchy–Schwarz and the decreasing Riemann sums. This square root is bounded by \(X_r^{4r}\), and \(J_r3^r\le X_r^{3r}\). Including the boundary \((r-1)!\) in the coefficient, \(B_r\le X_r^{20r^2}\) follows. This proves (1), and it holds also for the absolute stage-weight bounds in the general note.

For the matching weights the pole budget proved there is at least \(2^{-r-3}k^2\). At \(r\le c\sqrt{\log k/\log\log k}\) the logarithm of \(2^{r+3}X_r^{20r^2}\) is at most \((10c^2+o(1))\log k\), uniformly in this range by monotonicity. For \(10c^2<1\), its value is strictly below \(\log k\) for all sufficiently large \(k\). Subtracting \(\kappa_r(Y)/(r-1)!\) from the pole budget proves the simultaneous trace claim.

## A dimension-uniform lower variance bound

The W24 owner supplied the following short bound. Conditional on the discrete succession of stage departures and particle deaths, the holding times are independent exponentials with their state-dependent rates. Along a path there are at most \(2k\) positive holding scales \(\alpha\): there are at most \(k\) stage departures and \(k\) particle deaths. The conditional mean is \(\sum\alpha\) and conditional variance is \(\sum\alpha^2\). Cauchy–Schwarz on each path, total variance, and Jensen give
$$
 \operatorname{Var}Y\ge E\sum\alpha^2\ge (E Y)^2/(2k).
$$
The cost is at least the sum of the \(k\) smallest entries among the \(mn\) independent unit-rate exponentials. The expected \(j\)-th smallest entry is \(\sum_{\ell=0}^{j-1}(mn-\ell)^{-1}\ge j/(mn)\). Consequently \(E Y\ge (k+1)/2\) and
$$
       \operatorname{Var}Y\ge (k+1)^2/(8k).
$$
This includes \(k=1\). The fixed-order result at \(r=2\) also gives a uniform upper bound \(O(k)\).

For the exactly centered and variance-normalized variable, every fixed cumulant of order \(r\ge3\) hence tends uniformly to zero at rate \(O_r(k^{1-r/2})\). The mean is zero and variance one. The moment-cumulant formula yields all the standard Gaussian moments in the limit, and the standard normal is moment-determinate. Thus the stated convergence holds for every sequence of aspect ratios, without requiring an asymptotic formula for the variance. These statements refer only to the exponential matching cost in this note.
