# Almost every first sign row has no integer-flat completion

For the nine signed partition rows, write $F_w(z)=\sum_{j\ge0}\epsilon_{w,j}z^j$, with $\epsilon_{w,0}=1$ and $\epsilon_{w,j}\in\{-1,1\}$. Let $W_H$ be the length-$H$ words in the first row which occur in at least one product $C(z)=\prod_{w=1}^9F_w(z^w)$ that is integer-ternary through degree $H$. Then, for each $0<\kappa<1/3$,
$$\frac{|W_H|}{2^H}\ \ll_\kappa\ \left(\frac{\log H}{H}\right)^\kappa\qquad(H\ge2).$$

In particular a fair independent first row almost surely has a finite obstruction, even if the other eight rows are chosen after the whole first row is known. The set of infinitely completable first rows is compact, null, and nowhere dense. The argument leaves open whether that exceptional set is empty.

## Deterministic radial inequality

Let $p_n$ be the ordinary nine-part partition parity, represented by 0 or 1, and let $m$ be normalized angular measure. Its period $T=10080$ has 4860 ones. This follows by computing $D=\prod_{j=1}^9(1+x^j)$ in the binary field, checking $D$ divides $1+x^T$, and counting the coefficients of $(1+x^T)/D$. The exact replay is included. Consequently
$$(1-r^2)\sum p_n r^{2n}\ \longrightarrow\ \delta=27/56.$$

For any choice of full tails Jensen's formula gives $\int\log|F_w(r^we^{iwt})|\,dm(t)\ge0$. The logarithmic mean is additive on products. Thus
$$(1-r^2)\exp\left(2\int\log|F_1(re^{it})|\,dm(t)\right)
\le (1-r^2)\int|C(re^{it})|^2\,dm(t).$$
For a prefix flat through $H$, $|[z^n]C|^2=p_n$ through $H$. For every higher degree $n$, the unsigned count is at most $(n+1)^8$, since the eight multiplicities for parts 2 through 9 determine the remaining multiplicity. Set $r=\exp(-20\log H/H)$ and $a=1-r^2$. Uniformly over all tails,
$$a\sum_{n>H}(n+1)^{16}r^{2n}=o(1).$$
Indeed $r^{2n}\le H^{-20}\exp(-20n\log H/H)$ for $n>H$, and summing the latter exponential times the sixteenth power gives $O((H/\log H)^{17})$. By Parseval the displayed radial logarithmic mean squared, with its factor $a$, is at most $\delta+o(1)$. Every extension of a first prefix in $W_H$ obeys this bound at $r$, since the flat finite cofactor choices may be continued arbitrarily.

## Angular logarithmic mean of a random row

Let $\xi_j$ be independent fair signs for $j\ge0$ and
$$Z(t)=\sqrt a\sum_{j\ge0}\xi_jr^je^{ijt},\qquad M=\int\log |Z(t)|\,dm(t).$$
Multiplying the entire series by $\xi_0$ sets the constant term to one and leaves all positive signs independent. It preserves every absolute value. Let $G$ be a standard circular complex Gaussian with $\mathbb E|G|^2=1$. Then $|G|^2$ has mean-one exponential distribution and $m_0=\mathbb E\log|G|=-\gamma/2$, where $\gamma$ is Euler's constant. We prove
$$\mathbb E(M-m_0)^2\ll_\kappa a^\kappa\qquad(0<\kappa<1/3).$$

We use Corollary 1.2 of F. Nazarov, A. Nishry, and M. Sodin, *Log-integrability of Rademacher Fourier series, with applications to random analytic functions*, St. Petersburg Math. J. **25** (2014), 467–494, DOI [10.1090/S1061-0022-2014-01300-3](https://doi.org/10.1090/S1061-0022-2014-01300-3). For each fixed $p<\infty$ it bounds $\mathbb E\int|\log|Z(t)||^p\,dm(t)$ uniformly in $r$; our Fourier coefficient vector has squared norm $a/(1-r^2)=1$.

Here are the estimates giving the rate. It suffices to consider small $a$. Take $\varepsilon=a^{1/6}$ and $K=1+|\log\varepsilon|$. Use a smooth radial $g$ equal to $\log|z|$ on $2\varepsilon\le |z|\le1/\varepsilon$, constant on $|z|\le\varepsilon$ and $|z|\ge2/\varepsilon$, with $|g|\ll K$ and derivatives of order $1\le j\le4$ bounded by $C_j\varepsilon^{-j}$. Such a function follows by smoothly interpolating the derivative $1/u$ on the two transition annuli, taking $g(1)=0$. For $g(z_1)g(z_2)$ the fourth-derivative bound is $O(K\varepsilon^{-4})$.

At one or two fixed angles replace each Rademacher coefficient by an independent standard real Gaussian multiplier. Taylor expansion through order three in each replaced multiplier cancels those moments. For any smooth bounded test $\Phi$ the resulting expectation error is at most
$$C\|D^4\Phi\|_\infty\sum_{j\ge0} a^2r^{4j}\ll a\|D^4\Phi\|_\infty.$$
For the pair, the coefficient vectors have norm $\sqrt{2a}\,r^j$. The same estimate follows from finite truncation and passage to the limit. In particular the error is $O(Ka^{1/3})$ for the two-point smooth log test.

The Gaussian covariance matrix is within $O(a^{2/3})$ of $\tfrac12 I$ except on an angular set of measure $O(a^{1/3})$. Exclude neighborhoods of radius $a^{1/3}$ of $2t=0$, $2s=0$, $t-s=0$, and $t+s=0$ modulo $2\pi$, retaining just the applicable conditions for one point. The geometric denominator in every covariance correction is $a/(1-r^2e^{iv})$, which gives the stated bound outside these neighborhoods. Couple the two centered Gaussian vectors through their positive covariance square roots. The square-root difference is $O(a^{2/3})$ because the limiting covariance is a scalar matrix with eigenvalues $1/2$. The one- and two-point smooth log tests have Lipschitz norm at most $CK/\varepsilon$. On the excluded sets use the uniform bound $O(K^2)$. Writing $T_g=\int g(Z(t))\,dm(t)$ and $\mu_g=\mathbb E g(G)$, the one- and two-point comparisons give
$$|\mathbb E T_g-\mu_g|+|\mathbb E T_g^2-\mu_g^2|\ll K^2 a^{1/3}.$$
In the second comparison the limiting pair consists of independent circular Gaussians. Also $|\mu_g|=O(1)$ by integrability of the Gaussian logarithm and the truncation estimates below.

For the error from clipping, under the joint sign/angular distribution
$$\mathbb P(|Z|<2\varepsilon\text{ or }|Z|>1/\varepsilon)\ll a^{1/3}.$$
The upper tail follows from $\mathbb E|Z|^2=1$. For the lower tail take a smooth bump equal to one on $|z|\le2\varepsilon$ and zero on $|z|\ge3\varepsilon$. Its fourth derivatives are $O(\varepsilon^{-4})$. Use the one-point replacement and covariance bounds above. The Gaussian disk has probability $O(\varepsilon^2)$, and the three errors are $O(a\varepsilon^{-4}+a^{1/3}+a^{2/3}/\varepsilon)$. The same small exceptional probability holds for $G$ itself.

By Hölder and the quoted $p$-th log-moment bound, for any fixed $p>2$,
$$\mathbb E\int|\log|Z|-g(Z)|^2\,dm
 \ll_p a^{(1-2/p)/3}+K^2a^{1/3}.$$
The Gaussian has finite logarithmic moments of every fixed order and obeys the same estimate. Jensen's inequality controls $(M-T_g)^2$ by the displayed angular integral. Combine the estimates, taking $p$ large enough that $(1-2/p)/3>\kappa$, to obtain the asserted angular mean-square bound.

## Counting finite words

The strict constant gap is $e^{-\gamma}>27/56$ (approximately $0.56146$ versus $0.48214$). Thus the deterministic inequality for a flat prefix implies $M\le m_0-c$ at the chosen radius for all large $H$, with a fixed $c>0$. Chebyshev gives $\mathbb P(W_H)\ll_\kappa a^\kappa$, and $a\asymp\log H/H$. Each length-$H$ word has probability $2^{-H}$.

The space of all nine infinite sign rows is compact. Integer flatness imposes a closed finite-coordinate condition at each degree, so the projection of the set satisfying all degrees is compact. The counting estimate gives zero Bernoulli measure, and each nonempty prefix cylinder has positive measure. The projection hence has empty interior. In contrast, every first row admits a full ternary completion modulo four.

## A short deterministic example

If the first four signs of the first row are all minus, there is no integer-flat completion even through degree 14. By the substitution $z\mapsto-z$, the initial signs $+,-,+,-$ give another example. At $x=16/29$ the first row is at most $(1-2x+2x^5)/(1-x)<0$, so it has a positive real zero $z\le x$. Let $A_n$ be the ordinary unsigned nine-part partition numbers. If a full product is flat through 14, then for every $0\le z\le x$ it is at least
$$1-\sum_{n=1}^{14}p_n x^n-\sum_{n>14}A_nx^n
=2-\prod_{w=1}^9(1-x^w)^{-1}+\sum_{n=1}^{14}(A_n-p_n)x^n>0.$$
The rational inequality contradicts the real zero of the first row. The script **check.py** verifies both signs and the parity density. This is an explicit upper bound on a failure degree; no sharpness assertion for that short prefix is needed.
