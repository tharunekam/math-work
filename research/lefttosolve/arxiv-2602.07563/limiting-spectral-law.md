# The limiting distribution of the matching numerator zeros

Let \(N=k(k-1)/2\), \(k\ge2\), and put \(u=kz/(mn)\).
Write \(P(0)=1\) for the cleared matching-recurrence numerator and
\(P(u)=\prod_{h=1}^N(1-\lambda_h u)\) as in the
[quotient construction](SPECTRAL_REDUCTION.md). Thus the points we count
are the reciprocal zeros, with their algebraic multiplicities.

**Theorem.** Along any sequence of integer boards \(m,n\ge k\to\infty\)
such that \(k/m\to p\) and \(k/n\to q\), with \(p,q\in[0,1]\), the
empirical probability measure \(N^{-1}\sum_h\delta_{\lambda_h}\)
converges weakly on \(\mathbb C\) to the law of
\[
           \frac{X-Y}{(1-pY)(1-q+qX)},
\]
where \((X,Y)\) has density two on \(0<Y<X<1\). In particular, the
limiting measure is real and supported on \([0,1]\), even though individual
finite-dimensional eigenvalues may be nonreal. Independently of the board
dimensions, only \(O_K(k)\) numerator zeros can belong to any fixed compact
\(K\subset\mathbb C\setminus[1,\infty)\). An explicit bound is given below.
This theorem does not exclude an individual zero from the open unit disk.

## Count zeros in the whole slit plane

Use the [positive holding-path representation](unit-disk-zero-mass.md)
of the normalized rational transform \(F=P/Q\). Each path contributes
a product of at most \(2k-1\) factors \(1/(1-\alpha u)\), \(0<\alpha\le1\);
the path weights are nonnegative and sum to one. This is a rational identity;
it does not require the defining exponential integral to converge on the
whole slit plane. There is no denominator zero there, so zeros of \(F\)
and \(P\) there agree including multiplicity.

The function \(u(w)=4w/(1+w)^2\) sends the open unit disk conformally onto
\(\mathbb C\setminus[1,\infty)\). Indeed its inverse is
\((1-\sqrt{1-u})/(1+\sqrt{1-u})\), with square root of positive real
part. A holding factor lifts to
\[
  \frac{(1+w)^2}{1+2(1-2\alpha)w+w^2}.
\]
The two denominator roots lie on the unit circle, also for repeated roots
at the endpoints \(\alpha=0,1\). Hence its modulus on \(|w|\le R<1\)
is at most \(((1+R)/(1-R))^2\). By positivity the same product bound
with exponent \(2(2k-1)\) holds for \(G(w)=F(u(w))\). Since \(G(0)=1\),
Jensen's formula gives, for \(0<r<R<1\),
\[
 \#\{G(w)=0:\ |w|\le r\}
 \ \le\ \frac{2(2k-1)}{\log(R/r)}\log\frac{1+R}{1-R}.
\tag{1}
\]
Use radii increasing to \(R\) if a zero lies on its circle. The inverse
image of any compact subset of the slit plane lies in such a disk.

In the eigenvalue coordinate \(\lambda=1/u\), the boundary \(|w|=e^{-h}\)
maps to the ellipse \(\lambda=1/2+(w+1/w)/4\) with foci 0 and 1;
\(|w|<e^{-h}\) is its unbounded exterior. Consequently the number on
or outside that ellipse is at most
\[
          \frac{4(2k-1)}{h}\log\coth(h/4),\qquad h>0.
\tag{2}
\]
Here (1) is used at \(r=e^{-h}\), \(R=e^{-h/2}\). Any fixed neighborhood
of \([0,1]\) contains such a filled ellipse. Dividing (2) by \(N\) proves
tightness and that every subsequential weak limit is supported on the
real segment. It also allows \(h\downarrow0\) with
\(\log(1/h)/(kh)\to0\). There is no inference that individual outliers
approach the segment.

In fact let \(g(\lambda)=\operatorname{arcosh}(|\lambda|+|1-\lambda|)\),
zero on the segment. The ellipse identity above gives \(g=-\log|w|\)
off the segment. Jensen with \(R=e^{-1/k}\) directly bounds
\(\sum_h(g(\lambda_h)-1/k)_+\) by
\(2(2k-1)\log[(1+R)/(1-R)]\). Adding \(N/k\) yields
\(N^{-1}\sum_h g(\lambda_h)=O(\log k/k)\) uniformly in the board.

## Identify the measure without assuming high moments of outliers

The denominator \(Q(u)\) is the product of \(D=k(k+1)/2\) terms \(1-\alpha_{ij}u\):
\[
 \alpha_{ij}=\frac{mn(i-j)}{k(m-j)(n-k+i)},\qquad 0\le j<i\le k .
\]
Write \(\nu_k=D^{-1}\sum_{ij}\delta_{\alpha_{ij}}\) and
\(\mu_k=N^{-1}\sum_h\delta_{\lambda_h}\). Both are probability measures.
The real numbers \(\alpha_{ij}\) lie in \([0,1]\).
The [unit-circle Jensen estimate](unit-disk-zero-mass.md) gives
\(\sum_h\log^+|\lambda_h|\le(2k-1)\log(2)/2\);
bounded numbers of large eigenvalues must still be handled when passing
to an unbounded observable.

Fix \(a>0\), set \(r=a/2\), and average \(\log|F(u)|\) on the circle
\(u=-a+r e^{i\theta}\). The average is at most zero: the entire circle is
in the left half-plane, where every holding factor has modulus at most one.
By Jensen centered at \(-a\), the average is at least
\(\log F(-a)=\log E e^{-aY}\ge -aEY\ge-2ak\), since
\(Y=mnC/k\) has at most \(2k-1\) positive mean-at-most-one holdings.
Zeros on the circle are integrable logarithmic singularities; equivalently
the same result follows by a limit in its radius. For every \(\lambda\)
the average of the corresponding linear factor is exactly
\[
 H_a(\lambda)=\log\max\{|1+a\lambda|,\ (a/2)|\lambda|\}.
\]
This is continuous for every complex \(\lambda\), even at \(-1/a\);
it is bounded below by \(\log(1/3)\), since
\(1\le |1+a\lambda|+a|\lambda|\). For nonnegative real \(\lambda\)
it equals \(\log(1+a\lambda)\). Subtracting the denominator terms yields
the exact finite comparison
\[
 0\ \le\ \frac{D}{N}\int\log(1+as)\,d\nu_k(s)
            -\int H_a(\lambda)\,d\mu_k(\lambda)
 \ \le\ \frac{2ak}{N}.
\tag{3}
\]

To pass to a weak limit, clip \(H_a\) above a fixed threshold exceeding
its maximum on \(|\lambda|\le2\). The discarded integral is \(o(1)\):
outside this disk \(H_a\le\log^+|\lambda|+O_a(1)\), the fraction of
these eigenvalues is \(O(1/k)\), and the normalized sum of their positive
logarithms is \(O(1/k)\). On the limiting segment the clipping has no effect.
Since \(D/N\to1\), (3) shows that any joint weak limits \(\mu,\nu\)
satisfy \(\int\log(1+as)\,d\mu=\int\log(1+as)\,d\nu\) for every \(a>0\).
The two measures are probabilities on \([0,1]\); expanding at \(a=0\)
gives equality of all power moments, and polynomial approximation proves
\(\mu=\nu\). Applying this to subsequent weak limits identifies the entire
sequence whenever the pivot measures converge. Comparing raw complex
power sums would not by itself justify passage through exceptional outliers.

## The triangular limit and examples

Writing \(x=i/k,\ y=j/k,\ p_k=k/m,\ q_k=k/n\) makes the pivot exactly
\((x-y)/[(1-p_k y)(1-q_k+q_k x)]\).
The equally weighted triangular grid tends to the density-two law above.
On compact subsets of the open triangle the expression converges
uniformly to its displayed limit. The omitted boundary strips have
arbitrarily small asymptotic grid mass, so bounded continuous test functions
give the asserted convergence even when \(p=1\) or \(q=1\).
The reflection \((x,y)\mapsto(1-y,1-x)\) interchanges \(p,q\).
The limiting variable is strictly positive with probability one. Inversion on
the Riemann sphere then also gives weak convergence of the empirical
**numerator-zero** measures on the plane to the law of its reciprocal:
the limiting measure has no atom at infinity.

* When \(p=q=0\) the law has density \(2(1-s)\), \(0<s<1\).
* At \((p,q)=(1,0)\) or \((0,1)\) the law is uniform on \([0,1]\):
  conditional on \(X=x\), \((X-Y)/X\) is uniform.
* On square boards \((p,q)=(1,1)\) its distribution function for
  \(0<t<1\) is \(2t\int_0^1 x(1-x)/(1-tx)\,dx\). Indeed the portion
  with value at most \(t\) is \(x(1-t)/(1-tx)\le y\le x\).

There is an explicit distribution function for **every** aspect pair.
For \(0<t<1\) set \(D_t=(1-pt)(1-qt)\), \(v=pqt(1-t)/D_t\), and
\(\Psi(v)=2[(1+v)\log(1+v)-v]/v^2\), continuously extended by \(\Psi(0)=1\).
Then the probability of a limiting eigenvalue exceeding \(t\) is
\[
                  \frac{(1-t)^2}{D_t}\,\Psi(v).
\]
Indeed put \(b(x)=1-q+qx\) and \(x_0=t(1-q)/(1-qt)\).
Above threshold, \(x>x_0\) and \(0<y<(x-tb(x))/(1-ptb(x))\).
Integrating this triangle slice, then setting \(s=(1-x)/(1-x_0)\),
gives \(2(1-t)^2D_t^{-1}\int_0^1(1-s)/(1+vs)\,ds\), as claimed.

Equations (1)–(3) and the limiting law are analytic statements for all
integer matching boards. They are not a Lean checker verdict on Wästlund's
full nonvanishing conjecture.
