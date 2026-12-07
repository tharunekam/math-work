# Necessary distortion of the small-prime mask at any positive tangent

Let \(F'(x)=d\in(0,\infty)\) at an interior point for the ordinary totient-ratio law. Fix a bounded interval \(I\) of positive length. With \(h\downarrow0,\ L=\log(1/h)\), condition the ordinary prime mask on \(R\in x+hI\) and call this probability \(Q_h\). For fixed \(30/43<\theta<1\), write
\[
  C_h=\frac1L\sum_{p\le h^{-\theta}}B_p\log p,\qquad
  U_h=\frac1L\sum_{h^{-\theta}<p\le h^{-1}}B_p\log p.
\]
The companion moving-prime Poisson theorem gives convergence of \(U_h\) to \(U=\sum t\) on a Poisson process with intensity \(dt/t\) on \((\theta,1]\); its probability of an empty interval is \(\theta\). The upper endpoint has zero intensity. This paper specifies the consequences of that input, including the ordinary comparison distribution.

First \(C_h+U_h\ge1-o(1)\) in \(Q_h\)-probability. For a prime \(p>1/h\), the omitted-prime law \(\mu^{(p)}\) obeys \((1-1/p)\mu^{(p)}\le\mu\). The window for all the other factors given \(B_p=1\) is \((1-1/p)^{-1}(x+hI)\), contained in a fixed \(x+h[-M,M]\). Differentiation gives mass \(O_x(h)\) there, and the conditioning window has mass asymptotic to \(d|I|h\). Thus \(Q_h(B_p=1)\ll1/p\) uniformly. The conditional expected tail loss after \(1/h\) is \(O(\sum_{p>1/h}p^{-2})=O(h/L)\), so outside \(Q_h\)-probability \(O(1/L)\) the tail decrease is at most \(h\). The squarefree prefix \(m=\prod_{p\le1/h}p^{B_p}\) then has \(R_m\in x+h[-M',M']\) for a fixed \(M'\).

For such an anchor, prescribe through \(1/h^2\) exactly the prime divisors of \(m\), all at most \(1/h\). Its cylinder probability is \(\gg1/(mL)\) independently of the size of \(m\). The remaining reciprocal sum has mean \(O(h^2/L)\), hence with probability tending to one its ratio is within \(h\) of the anchor. The true ordinary measure of the resulting enlarged window is \(O_x(h)\), forcing \(m\gg_x1/(hL)\). This proves the claimed prefix bound with explicit loss \(O_x(\log L/L)\) and exceptional probability \(O_x(1/L)\). No uniform integrability of prefix heights is needed.

Consequently
\[
  \liminf_{h\downarrow0}\mathbb E_{Q_h}\min(C_h,1)
  \ge\mathbb E(1-U)_+
  =\theta\{\theta+\log(1/\theta)\}>\theta.
\]
Indeed \(C_h\ge0\), the positive-part truncated function is bounded and Lipschitz, and on the good event it differs from its necessary lower bound by \(O_x(\log L/L)\). In computing the expectation, two marks already sum to more than one; the empty case contributes \(\theta\) and the single-mark cases contribute \(\theta\int_\theta^1(1-t)dt/t\). In contrast the unconditioned mean of \(C_h\) is \(\theta+o(1)\) by the prime number theorem. Even this bounded statistic detects a definite bias in the small-prime mask.

## A stronger lower bound in total variation

Let \(P_{\le h^{-\theta}}\) and \(Q_{h,\le h^{-\theta}}\) denote the respective marginal laws on the small primes. With total variation normalized as the supremum over events,
\[
 \liminf_{h\downarrow0}
   d_{\rm TV}(Q_{h,\le h^{-\theta}}, P_{\le h^{-\theta}})
 \ \ge\ \theta-1+e^{-\gamma}
            \left(\frac2\theta-1-\frac{\log(1/\theta)}{\theta}\right).
\]
For \(\theta=0.7\) this exceeds 0.45. As \(\theta\uparrow1\) the lower bound tends to \(e^{-\gamma}\). This concerns measures of the full low-prime mask, even while the high-prime exponent counts obey their ordinary Poisson law.

To see this, fix \(0<\eta<1-\theta\). The empty upper band has limiting probability \(\theta\) under \(Q_h\). On that event, apart from a probability tending to zero, \(C_h\ge1-O_x(\log L/L)>1-\eta\). Thus \(Q_h(C_h\le1-\eta)\le1-\theta+o(1)\).

For completeness set \(Y=h^{-\theta}\), \(1<z<2\), and \(a(n)=\mu_{\rm Mob}(n)^2/\varphi(n)\). Here \(\mu_{\rm Mob}\) is the Möbius function. For the ordinary mask we have exactly
\[
 P\!\left(\prod_{p\le Y}p^{B_p}\le Y^z\right)
    =V(Y)\!\!\sum_{\substack{n\le Y^z\\P^+(n)\le Y}}\!a(n),\qquad
 V(Y)=\prod_{p\le Y}(1-1/p).
\]
One has \(A(X)=\sum_{n\le X}a(n)=\log X+O(1)\) for \(X\ge1\). Indeed \(a=(n\mapsto1/n)*b\), where the Euler factor for \(b\) has coefficients \(1,\ 1/(p(p-1)),\ -1/(p(p-1))\) at powers \(0,1,2\). The Euler product gives \(\sum b(n)=1\) and \(\sum |b(n)|(1+\log n)<\infty\). Summing the harmonic inner sum and truncating the absolutely convergent logarithmic moment proves the estimate.

Writing \(X=Y^z\), at most one prime above \(Y\) divides a squarefree \(n\le X\); the remaining factor is less than \(Y\). The last restricted sum is therefore
\[
      A(X)-\sum_{Y<p\le X} A(X/p)/(p-1).
\]
Mertens' product and partial summation with the prime number theorem now give the limit \(e^{-\gamma}(z-\int_1^z(z-t)dt/t)=e^{-\gamma}(2z-1-z\log z)\). Apply it at \(z=(1-\eta)/\theta\), then let \(\eta\downarrow0\). Comparing the probabilities of the single event above gives the stated total variation lower bound.

To rule out the proposed positive derivative using this route one would need an incompatible upper bound for the actual conditioned small-prime mask, or a lower probability of a genuinely short prefix while its omitted tail is small. The upper-band Poisson law alone does not supply either of those conclusions.
