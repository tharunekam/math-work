# Limiting spectral law, independent review and explicit distribution

I checked the [limiting spectral law](../limiting-spectral-law.md) at SHA-256 `8d5e5f7d5f4661e99bef268261f1937da6bb1e0d4dc2aa23dd471332d5e27939`. Its argument proves weak convergence of the empirical reciprocal numerator zeros for every sequence of integer matching boards with convergent aspect ratios and increasing rank. It also bounds the number of zeros in each compact subset of the slit plane by a constant times the rank. Below is an independent derivation of its analytic estimates and a closed-form distribution for every aspect pair.

## Slit estimates and identification

Let $N=k(k-1)/2$, $D=k(k+1)/2$. On $u=4w/(1+w)^2$ the reciprocal of a holding denominator has numerator $(1+w)^2$ and denominator $(1-e^{i\phi}w)(1-e^{-i\phi}w)$ with $\cos\phi=2\alpha-1$, where $0\le\alpha\le1$. Its modulus on $|w|\le R<1$ is at most $[(1+R)/(1-R)]^2$. The positive mixture over at most $2k-1$ such factors, and $F(0)=1$, give the stated multiplicity bound by Jensen. The denominator of $F=P/Q$ has no zero off the cut $[1,\infty)$. Under inversion $1/u=(2+w+w^{-1})/4$, the smaller $w$-disk maps to the exterior of the stated ellipse. The point $w=0$ is harmless since $F(0)=1$. Any zero eigenvalues at the origin are already on the real segment. Fixed ellipses give tightness, and every compact neighborhood disjoint from $[0,1]$ eventually has asymptotically zero mass. In particular all weak limits are supported on the segment.

At $u=-a+(a/2)e^{i\theta}$ for $a>0$, each holding factor has modulus at most one, and Jensen at the center gives circle mean $\log|F|\ge\log E e^{-aY}\ge-a E Y\ge-2ak$. Zeros on the circle have integrable logarithms. The mean logarithm of a complex numerator factor is therefore the continuous function
$$
 H_a(\lambda)=\log\max(|1+a\lambda|,(a/2)|\lambda|).
$$
It is at least $-\log3$ by the triangle inequality. The difference $H_a-\log^+|\lambda|$ is bounded, using the second term for a lower bound at infinity. If $|\lambda|>2$, the unnormalized sum of $\log^+|\lambda|$ is $O(k)$ by the previous unit-circle Jensen theorem, and the count itself is $O(k)$. Thus truncating $H_a$ above its maximum on the radius-two disk costs $O_a(k/N)$ in its empirical mean. This controls even isolated eigenvalues of large modulus. On $[0,1]$ the observable equals $\log(1+a\lambda)$. Taking limits in the circle-mean inequality gives the same transform as the limiting diagonal pivot law. Expanding for $|a|<1$ yields the moments of the two compactly supported limiting probabilities; uniqueness follows by polynomial approximation. This passage uses no bound on the raw high power moments of the empirical outliers.

For the diagonal pivots, grid coordinates $(i/k,j/k)$ and parameters $(k/m,k/n)$ give exactly the displayed aspect function. Uniform convergence on compact subsets of the open triangle and boundedness of continuous test functions handle simultaneous $p=q=1$. The diagonal, horizontal and vertical boundary strips carry arbitrarily small limiting mass. This verifies identification of the full sequence.

## Distribution for every aspect pair

Let $(X,Y)$ have density two on $0<Y<X<1$ and
$$
 A=\frac{X-Y}{(1-pY)(1-q+qX)},\qquad 0\le p,q\le1.
$$
For $0<t<1$ put
$$
 D_t=(1-pt)(1-qt),\qquad z=\frac{pqt(1-t)}{D_t},\qquad
 \Psi(z)=\frac{2[(1+z)\log(1+z)-z]}{z^2},\quad \Psi(0)=1.
$$
The distribution is given by
$$
 \boxed{\displaystyle \Pr(A>t)=\frac{(1-t)^2}{D_t}\,\Psi(z).}
$$
Indeed put $b(x)=1-q+qx$ and $x_0=t(1-q)/(1-qt)$. The condition $A>t$ is equivalent to $x>x_0$ and $y<(x-tb(x))/(1-ptb(x))$. This upper limit lies between zero and $x$ since $px\le1$. With $L=1-x_0=(1-t)/(1-qt)$ and $v=(1-x)/L$, the triangle area times two becomes
$$
  \frac{2(1-t)^2}{D_t}\int_0^1\frac{1-v}{1+zv}\,dv,
$$
which gives the formula and its continuous $z=0$ interpretation. The survival function tends to one and zero at the two endpoints. The area formula is strictly decreasing on the open interval, so the support is the full segment.

At $p=q=0$ the survival function is $(1-t)^2$. At $(p,q)=(0,1)$ or $(1,0)$ it is $1-t$. In the square case the distribution function specializes to
$$
  \Pr(A\le t)=\frac{2(1-t)\log(1-t)+2t-t^2}{t^2}
             =2\sum_{j\ge1}\frac{t^j}{(j+1)(j+2)} .
$$
Integration of the positive series gives $EA=4-\pi^2/3$, since $\sum_{h\ge2}1/[h^2(h+1)]=\zeta(2)-3/2$. The left endpoint slope of the distribution function at all aspect pairs is $2-p-q+pq/3$, from $\Psi(z)=1-z/3+O(z^2)$. At the right endpoint its survival decays quadratically when $p,q<1$, linearly with positive coefficient when exactly one aspect equals one, and as $2(1-t)\log(1/(1-t))$ in the square case.
