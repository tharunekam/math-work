# Large coordinate faces of a graph with extremal signed statistics

Use the compact nested sets \(K_m\) of *signed_square_prices.md*. Write \(p_*=\max_K p\), let \(s_0\) be the least signed imbalance on that maximizing face, and put \(z=(p_*,s_0)\). If square-free graphs \(G_n\) have \((p(G_n),s(G_n))\to z\), then for **every** choice of face dimensions \(m_n\le n\) with \(m_n\to\infty\), the pair for a uniformly random \(m_n\)-dimensional coordinate face of \(G_n\) converges to \(z\) in probability and in mean absolute deviation. The nested-set construction supplies such a sequence of saturated graphs without assuming the Erdős conjecture.

Let \(p_m=\max_{K_m}p\). For \(\tau>0\), define \(b_m(\tau)\) to be the minimum \(s\) on \(K_m\cap\{p\ge p_*-\tau\}\). This is well-defined because \(z\in K_m\). For all \(m_j\to\infty\) and \(\tau_j\downarrow0\) we have \(b_{m_j}(\tau_j)\to s_0\). Indeed, compactness gives cluster points of minimizers in every fixed closed \(K_\ell\). Their first coordinate is \(p_*\), and their second coordinate is bounded above by \(s_0\), hence equals \(s_0\).

For a finite \(G\) and a uniform \(m\)-face \(F\), both normalized coordinates are unbiased: \(\mathbb E p_F=p(G)\) and \(\mathbb E s_F=s(G)\). Since \(p_F\le p_m\), Markov's inequality gives
\[
\Pr(p_F<p_*-\tau)\le\frac{p_m-p(G)}{p_m-p_*+\tau}.
\]
Put \(B=\{p_F<p_*-\tau\}\). On its complement \(s_F\ge b_m(\tau)\); everywhere \(s_F\ge-1\). Consequently
\[
\begin{aligned}
 \mathbb E|p_F-p_*|&\le (p_m-p_*)+(p_m-p(G)),\\
 \mathbb E|s_F-s_0|&\le s(G)-s_0+
  2\left[s_0-b_m(\tau)+(1+s_0)\Pr(B)\right].
\end{aligned}
\]
The first estimate uses the triangle inequality from the common upper bound \(p_m\). The second uses \(|t|=t+2(-t)_+\) and \(b_m(\tau)\le s_0\). Take \(\tau_n=\sqrt{p_{m_n}-p(G_n)}+1/\sqrt{m_n}\). Both displayed bounds tend to zero. Monotonicity of \(\tau_n\) is immaterial in the compactness argument, which only requires convergence to zero. This proves simultaneous concentration without an exchange of a derivative and a finite-dimensional limit.

At any fixed number of random faces the conclusion holds jointly by a union bound, even with dependence, as long as every face has the uniform marginal of its designated dimension. Thus if \(p_*>1/2\) then there are saturated near-extremal graphs in every sufficiently high dimension for which a typical growing coordinate face retains both the same positive density excess and a signed imbalance tending to \(s_0\ge4(p_*-1/2)^2\). Producing a systematic obstruction on a nonvanishing proportion of those faces would exclude such a pair. The concentration assertion itself allows a positive imbalance.
