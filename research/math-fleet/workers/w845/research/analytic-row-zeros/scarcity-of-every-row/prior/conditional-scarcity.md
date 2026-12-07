# A uniform conditional estimate and superpolynomial first-row scarcity

Retain the notation of *Almost every first sign row has no integer-flat completion*. Thus $W_H$ is the set of first-row prefixes of length $H$ which occur in a nine-row signing flat through ordinary degree $H$. For every $\eta<1/6$ with $\eta>0$, all sufficiently large $H$ satisfy
$$\frac{|W_H|}{2^H}\le \exp\!\left[-\eta\frac{(\log H)^2}{\log\log H}\right].$$
This follows from an estimate uniform in the signs of an initial segment. If $m\le H/(1000\log H)$ and that segment of length $m$ is prescribed arbitrarily, then for every $0<\kappa<1/3$ the conditional probability of membership in $W_H$ is $O_\kappa((\log H/H)^\kappa)$. The membership test concerns integer flatness with all eight cofactors free.

## A uniform logarithmic estimate under deterministic translation

Put $a=1-r^2$ and $Z(t)=\sqrt a\sum_{j\ge0}\xi_j r^j e^{ijt}$, where the $\xi_j$ are independent fair signs. For arbitrary deterministic measurable $h(t)$ satisfying $\int|h|^2\,dm\le1$, and each fixed finite $p>0$,
$$\mathbb E\int |\log|Z(t)+h(t)||^p\,dm(t)\ll_p 1$$
uniformly as $r\uparrow1$. For positive logarithms use $(\log_+ x)^p\ll_p x^2$ and the angular second moment. For negative logarithms let $Z'$ be an independent copy. At each angle the square of the probability of $|Z+h|<s$ is bounded by the probability of $|Z-Z'|<2s$. Cauchy–Schwarz after angular integration gives
$$\mathbb P_{\xi,t}(|Z+h|<s)^2\le\mathbb P_{\xi,\xi',t}(|Z-Z'|<2s).$$

The coefficients of $Z-Z'$ have the same joint law as $2\sqrt a\,r^j d_j e_j$, where the $d_j$ are independent Bernoulli selectors of mean $1/2$ and the $e_j$ independent fair signs, independent of the selectors. The conditional squared norm is $V^2=4a\sum_{j\ge0} d_jr^{2j}$. For each fixed $q$, $\mathbb E|\log V|^q\ll_q1$. Indeed, with $N=\lceil1/a\rceil$, at least $N/4$ of the first $N$ selectors are present except on a set of probability $O(e^{-c/a})$ by the binomial tail bound. On this event $V$ is between two positive absolute constants. Always $V\le2$ and $V\ge2\sqrt a\,r^L$, with $L$ the first selected index, of geometric distribution. These bounds control the bad contribution by $O_q((1+|\log a|)^q e^{-c/a}+|\log r|^q\mathbb E L^q)$.

Condition on the selectors and apply Corollary 1.2 of Nazarov–Nishry–Sodin to $(Z-Z')/V$. Together with the preceding bound this yields $\mathbb E\int|\log|Z-Z'||^q\,dm\ll_q1$. Take $s=e^{-u}$ in the symmetrization inequality and integrate its $O_q((1+u)^{-q/2})$ bound with $q>2p$. This proves the translation estimate. The uniformity covers deterministic shifts which vary with angle.

## Conditional Gaussian comparison

Let $G$ be a standard circular complex Gaussian, with $\mathbb E|G|^2=1$. For deterministic $h$ as above set $m_h=\int\mathbb E\log|G+h(t)|\,dm(t)$. The angular mean over the argument of $G$, conditional on its modulus, is $\log\max(|G|,|h(t)|)$. Therefore $m_h\ge-\gamma/2$. Jensen also gives a uniform upper bound by $\tfrac12\log(1+\|h\|_2^2)$.

The fourth-order comparison in the companion note gives uniformly
$$\mathbb E\left(\int\log|Z(t)+h(t)|\,dm(t)-m_h\right)^2\ll_\kappa a^\kappa,\qquad 0<\kappa<1/3.$$
Here are the details needed for uniformity. Take the same smooth clip $g$ and $\varepsilon=a^{1/6}$. Translating its argument at each angle changes none of its derivative bounds or its sup norm. Taylor replacement and comparison of the Gaussian covariances are unchanged. Off the two-angle exceptional set the reference Gaussian samples are independent, even after the two deterministic translations. Their integrated product expectation is the square of $\int\mathbb E g(G+h(t))\,dm(t)$. The small-disk concentration bound is still $O(a^{1/3})$, since any disk of radius $3\varepsilon$ has circular Gaussian probability $O(\varepsilon^2)$ uniformly in its center. The upper tail follows from the uniform second moment of $Z+h$. Apply the preceding uniform logarithmic moment and Hölder to remove the clip. For the translated Gaussian, the uniform small-disk bound gives all negative log moments, and the integrated second moment bounds positive ones. This proves the displayed variance estimate without any boundedness assumption on $h$ at individual angles.

## Uniform conditioning and iteration

Take $r=\exp(-20\log H/H)$. After fixing the first $m$ positive signs, the normalized full series in absolute value is distributed as
$$r^{m+1}\,|Z(t)+h(t)|,\qquad h(t)=\sqrt a\,r^{-(m+1)}\sum_{j=0}^{m}\epsilon_j r^j e^{i(j-m-1)t}.$$
Orthogonality gives $\|h\|_2^2=r^{-2(m+1)}-1$. If $m\le H/(1000\log H)$, then for all sufficiently large $H$ this is less than 1 and $(m+1)\log r\ge-0.021$. The deterministic bound in the companion note forces the normalized angular log mean of every extension of a viable prefix to be at most $\frac12\log(27/56)+o(1)$. The conditional reference mean is at least $-\gamma/2-0.021$, strictly larger. Chebyshev and the uniform comparison prove the stated conditional probability bound. The cofactors defining a flat prefix can depend on the first row.

Start with a sufficiently large fixed $H_0$ and take $H_{j+1}=\lceil2000H_j\log H_j\rceil$. Then $H_j\le H_{j+1}/(1000\log H_{j+1})$ eventually. The events of having a viable first prefix are decreasing in the horizon and measurable in the corresponding finite prefix. Conditional expectation using the preceding bound at each stage gives
$$\log \mathbb P(W_{H_j})\le-\sum_{i=1}^j\bigl(\kappa\log H_i-O_\kappa(\log\log H_i)\bigr).$$
If $y_i=\log H_i$, then $y_{i+1}-y_i=\log y_i+O(1)$. The increments of $y_i^2/(2\log y_i)$ are asymptotic to $y_i$, so $\sum_{i\le j} y_i\sim y_j^2/(2\log y_j)$. Also $y_{j+1}/y_j\to1$. Monotonicity interpolates the estimate to arbitrary $H$. Taking any $\kappa$ with $2\eta<\kappa<1/3$ proves the claim.

The only external analytic input beyond standard Gaussian approximation, Jensen, and elementary probability is F. Nazarov, A. Nishry, and M. Sodin, *Log-integrability of Rademacher Fourier series, with applications to random analytic functions*, Corollary 1.2, St. Petersburg Math. J. **25** (2014), 467–494. [DOI](https://doi.org/10.1090/S1061-0022-2014-01300-3)
