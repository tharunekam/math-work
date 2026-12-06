# A first-crossing criterion for the two one-sided slopes

Let \(B_p\) be independent with \(\Pr(B_p=1)=1/p\), let \(X=\prod_p(1-1/p)^{B_p}\), and write \(F\) for its continuous distribution function. Put \(R_m=\varphi(m)/m\) for squarefree \(m\), and take \(0<x<1\) with \(R_m\ne x\) for every \(m\). Define the antichain
\[
 {\cal A}_x=\{m:\ m\text{ squarefree},\ R_m<x<R_{m/P^+(m)}\}.
\]
Deleting the largest prime raises the ratio by the least amount, so these are precisely the divisor-minimal squarefree crossings. Consider two ordinary positive reciprocal sums
\[
 S(P)=\sum_{\substack{m\in{\cal A}_x\\P^+(m)>P}}\frac1m,\qquad
 U(h)=\sum_{\substack{m\in{\cal A}_x\\0<x-R_m\le h}}\frac1m .
\]

**Theorem.** The upper right Dini slope of \(F\) is finite if and only if \(S(P)=O(1/P)\). For every \(d_+\ge0\),
\[
 F'_+(x)=d_+\quad\Longleftrightarrow\quad
 P S(P)\ \longrightarrow\ e^\gamma x^2 d_+ .
\]
If the upper right slope is finite, then, for every \(d_-\ge0\),
\[
 F'_-(x)=d_-\quad\Longleftrightarrow\quad
 \frac{U(h)}{h\log(1/h)}\ \longrightarrow\ e^\gamma x d_- .
\]
Thus at \(x=3/4\) or \(5/8\) both tests use a single fixed antichain, without a moving cutoff in the overshoot sum. A finite positive full derivative is equivalent to both limits being finite and positive, the first limit being \(x\) times the second. The theorem does not evaluate either limit at those rationals.

### The marginal by greatest prime

Write \(V(z)=\prod_{q\le z}(1-1/q)\), \(R_{<p}=\prod_{q<p}(1-1/q)^{B_q}\), \(h_p=x/(p-1)\), \(M(h)=\Pr(0<X-x\le h)\), and
\[
 g_p=\Pr(0<R_{<p}-x\le h_p),\qquad
 a_p=\sum_{\substack{m\in{\cal A}_x\\P^+(m)=p}}\frac1m .
\]
An endpoint equality in the definition of \(g_p\) would give an attained ratio \(x\) after inserting \(p\). The probability of crossing for the first time at \(p\) is \(g_p/p\). The cylinder for each such \(m\) through \(p\) has weight \(V(p)/\varphi(m)\), with \(x(1-1/p)<R_m<x\). Therefore
\[
 a_p=(x+O_x(1/p))\,\frac{g_p}{p V(p)}. \tag{1}
\]

Suppose first \(M(s)=O(s)\). Partition \((0,h_p]\) into residual intervals \((s/2,s]\), \(s=2^{-j}h_p\). On each such event suppress the independent primes from \(p\) through \(Z=\max(p,8/s)\). The remaining ratio loss is at most \(\sum_{q>Z}B_q/q\), with mean \(O(1/(Z\log Z))\) by partial summation and the prime number theorem. With probability \(1-o(1)\) the loss is at most \(s/4\), so the completed ratio is in \((x,x+s]\). The probability of the suppression is bounded below by a constant times \(\log p/\log Z\), by Mertens' theorem. The original dyad has probability \(O(s\log Z/\log p)\); summing gives \(g_p=O(1/p)\). From (1) and partial summation, \(S(P)=O(1/P)\).

Conversely assume \(S(P)=O(1/P)\). Every fixed-ratio band \([Y,\lambda Y]\), \(\lambda>1\), then contains a prime \(q\) with \(g_q\le C_{x,\lambda}/Y\): by (1) the weighted sum \(\sum g_q\log q/q\) on the band is \(O(1/Y)\) while \(\sum\log q/q\to\log\lambda\). Constants are uniform over all sufficiently large \(Y\).

We record two comparisons at an **arbitrary** large prime \(p\). For fixed \(0<\eta<1/2\),
\[
 M((1-\eta)h_p)\le g_p+o_\eta(1/p),\qquad
 g_p\le M(h_p)+o(1/p). \tag{2}
\]
In the proof of the second comparison one first obtains \(g_p=O(1/p)\).

For the first comparison put \(E=\{0<X-x\le (1-\eta)h_p\}\). Test \(q_0=p\) and choose \(q_i\) in \([p2^{-i},1.1p2^{-i}]\) with \(g_{q_i}\le C2^i/p\), for \(1\le i\le J=\lfloor\log_2(p)/2\rfloor\). A test succeeds when \(0<R_{<q_i}-x\le h_{q_i}\). On \(E\) all prefixes exceed \(x\). Failure at \(p\) implies \(T=p\sum_{s\ge p} B_s/s\ge c_x\eta\), where \(s\) denotes primes, since \(R_{<p}-X\le\sum_{s\ge p} B_s/s\). Its probability is \(O_{x,\eta}(1/\log p)\).

If the first \(i\) tests fail, at \(q_0,\ldots,q_{i-1}\), then
\[
 i<\sum_{j<i}\frac{(q_j-1)(R_{<q_j}-x)}x
 \le C_x\left(1+K_i\right),\qquad
 K_i=\sum_{q_i\le s<p}B_s+T. \tag{3}
\]
Indeed the contribution of \(X-x\) sums geometrically to \(O_x(1)\). A prime \(s<p\) contributes at most \(x^{-1}\sum_{q_j\le s}q_j/s=O_x(1)\), and primes at least \(p\) contribute \(O_x(T)\). The same bound applies with the last test included and the same \(K_J\). The random variables \(K_i,T\) are independent of the \(q_i\)-prefix. For \(\lambda=(\log\log p)/2\),
\[
 \log {\mathbb E}e^{\lambda K_i}\le(e^\lambda-1)
 \left(\sum_{q_i\le s<p}\frac1s+p\sum_{s\ge p}\frac1{s^2}\right)
 \ll\frac{i+1}{\sqrt{\log p}}.
\]
Here dyadic prime upper bounds suffice since \(q_i\ge\sqrt p\), and \(e^{\lambda p/s}-1\le(p/s)(e^\lambda-1)\) for \(s\ge p\). Consequently for all \(i\) above an absolute-in-\(p\) cutoff depending on \(x\), the tail demanded by (3) is at most \((\log p)^{-c_x i}\).

If the first success is at \(q_i,\ i\ge1\), its probability on \(E\) is at most \(g_{q_i}\) times the indicated tail bound, using independence. For bounded \(i\), use the independent condition on \(T\) from initial failure instead. The geometric sum of these bounds is \(o_\eta(1/p)\). No success up through \(q_J\) costs at most \((\log p)^{-c_x J}=o(1/p)\), even without multiplying by a prefix probability. Success at \(p\) costs at most \(g_p\). This proves the first comparison.

Applying that comparison to a well-controlled prime in a fixed-ratio band below \(x/(2h)\) gives \(M(h)=O(h)\). The residual-dyad argument above now gives \(g_p=O(1/p)\) for all \(p\). For the reverse comparison fix \(\delta>0\) small. The portion \(0<R_{<p}-x\le\delta/p\) has probability \(O_x(\delta/p)\), with absolute-in-\(\delta\) limsup constant: extend the prefix with no further marks up to a prime \(q\asymp xp/\delta\) with \(h_q\ge\delta/p\). The no-mark probability tends to one for each fixed \(\delta\), and \(g_q=O(1/q)\). The independent loss after \(p\) exceeds \(\delta/(2p)\) with probability \(O(1/(\delta\log p))\). All other \(g_p\)-configurations complete to \(0<X-x\le h_p\). Multiply the last tail probability by \(g_p=O(1/p)\) and then send \(\delta\) down to zero. This proves the second comparison.

If \(M(h)/h\to d_+\), (2) gives \(p g_p\to x d_+\) after \(\eta\downarrow0\). From (1), Mertens, and \(\sum_{p>P}\log p/p^2\sim1/P\), this gives the necessary limit, including the zero case. Conversely, if \(P S(P)\to C\), then for any fixed \(0<a<b\)
\[
 \sum_{aP<p\le bP}g_p\,\frac{\log p}{p}
 =\frac{C e^{-\gamma}/x+o(1)}P(1/a-1/b).
\]
This follows from the difference \(S(aP)-S(bP)\), and holds also for \(C=0\) with an additive \(o(1/P)\) error. The total weight of the prime band tends to \(\log(b/a)\). With \(P=x/h\), average the first inequality in (2) over a short band strictly below \((1-\eta)P\) to bound \(M(h)\) from above. Average the second inequality over a short band strictly above \(P\) to bound it from below. The error terms in (2) are uniform along large primes by their proof. Move both band endpoints towards 1 and let \(\eta\downarrow0\). This gives \(M(h)/h\to C e^{-\gamma}/x^2\).

### The marginal by overshoot

Assume the equivalent upper-right bounds. By (1), the raw sum of \(1/\varphi(m)\) over primitive \(m\) with \(P^+(m)>P\) is \(O_x(1/P)\), and the total probability of these first crossings is \(\sum_{p>P}g_p/p=O_x(1/(P\log P))\). Write \(A(h)=\sum_{m\in{\cal A}_x,\,0<x-R_m\le h}1/\varphi(m)\), so \(U(h)=(x+O(h))A(h)\). Let \(L(h)=\Pr(x-h\le X<x)\), \(H=1/h\), and fix \(0<\eta<1\).

If \(X<x\), a finite first crossing exists, and the subsequent tail is independent. On \(x-h\le X<x\), its crossing has \(z=x-R_m\le h\), and any further selected prime \(s<cH\), where \(c=x/4\), would cause a loss of at least \(R_m/s>h\) for small \(h\). For \(P^+(m)\le cH\) the no-further-prime factor cancels \(V(P^+(m))\) in its cylinder weight. The probability of later crossings is \(O_x(h/\log H)\). Thus
\[
 L(h)\le V(cH) A(h)+O_x(h/\log H).
\]
Conversely, for \(z\le(1-\eta)h\) and \(P^+(m)\le H\) suppress all further primes through \(H\); the expected later ratio loss is \(O(h/\log H)\), so the probability it exceeds \(\eta h\) is \(o_\eta(1)\). Distinct primitive-crossing cylinders are disjoint. The resulting lower bound is
\[
 L(h)\ge (1-o_\eta(1))V(H)\left(A((1-\eta)h)-O_x(h)\right).
\]
These inequalities, \(V(H)\sim e^{-\gamma}/\log H\), and passage to \(\eta\downarrow0\) prove the asserted equivalence in both directions.

In particular, the arithmetic sum sorted by overshoot need not be truncated at a stated prime power. Sorting the same antichain by greatest prime controls the discarded contribution and independently characterizes the right slope. Estimates for primitive abundant numbers formulated with \(\sigma(n)/n\) or sorted only by \(n\) do not supply these two totient asymptotics.