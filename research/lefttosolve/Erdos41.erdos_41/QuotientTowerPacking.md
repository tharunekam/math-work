# Compatible finite-group B₃ sets lose critical density at every depth

Let \(G_0\leftarrow G_1\leftarrow\cdots\) be surjective homomorphisms of finite abelian groups with kernel sizes \(K_i=|G_{i+1}|/|G_i|\ge2\). Suppose \(S_i\subseteq G_i\) has distinct unordered three-term sums with repetitions allowed, and the image of \(S_{i+1}\) is contained in \(S_i\). Then
\[
 |S_i|\le13\bigl(|G_i|/2^i\bigr)^{1/3}.
\]
Thus no compatible tower retains positive normalized cubic density, irrespective of how fast its moduli grow. The exponential dependence on tower depth is optimal up to an absolute prefactor: take \(G_i=\mathbb Z/2^i\mathbb Z\) and a compatible singleton. Moreover, if some fixed \(s>1\) satisfies \(|G_{i+1}|\le |G_i|^s\) for all sufficiently large \(i\), then
\[
 |S_i|\ll_{s,G_{i_0},S_{i_0}} |G_i|^{(s-1)/(3s-2)}.
\]
For example, repeated squaring of the modulus allows exponent at most \(1/4\). Both assertions concern a construction strategy in finite groups. An integer B₃ sequence need not remain B₃ after reduction modulo any prescribed sequence of moduli.

## Packing inside a single quotient fiber

Let \(S\subset G\) be a nonempty B₃ set, let \(\pi:G\to H\) have kernel of size \(K\), and for \(r\in\pi(S)\) write \(n_r=|S\cap\pi^{-1}(r)|\). Every fiber obeys
\[
 K\ge n_r+n_r\binom{n_r}{2}
       +n_r\sum_{t\ne r}n_t(n_t-1).                               \tag{1}
\]
Indeed, the fiber \(\pi^{-1}(r)\) contains its \(n_r\) elements of \(S\). It also contains signed sums \(a+x-y\), with \(y\notin\{a,x\}\), of the following two forms.

* If \(a,x,y\) all project to \(r\), choose \(y\) in \(n_r\) ways and choose an unordered positive pair with repetition from the remaining \(n_r-1\) elements. This gives \(n_r\binom{n_r}{2}\) signatures.
* Choose \(a\) projecting to \(r\) and distinct \(x,y\) projecting to the same \(t\ne r\). This gives the final term of (1). The different residues of \(a,x\) fix their order.

These signed values are distinct. Equality \(a+x-y=a'+x'-y'\) yields equality of three-term multisets \(\{a,x,y'\}=\{a',x',y\}\); the excluded equalities force \(y'=y\), and the positive pairs agree after cancellation. No signed value belongs to \(S\). Indeed, equality \(a+x-y=z\in S\) would contradict pair-sum uniqueness, which follows by padding both pair sums with the same element of \(S\).

Write \(m=|S|\), \(n=|\pi S|\), \(\lambda=m/n\), \(u=\max_r n_r\), and \(T=\sum_t n_t(n_t-1)\). Taking a largest fiber in (1) gives
\[
 K\ge u+u\bigl(T-u(u-1)/2\bigr)\ge u+(u/2)T.
\]
By Cauchy–Schwarz, \(T\ge n\lambda(\lambda-1)\), while \(u\ge\lambda\). Therefore \(2K\ge n\lambda^2(\lambda-1)\ge n(\lambda-1)^3\), giving the finite projection estimate
\[
 m\le n+(2K n^2)^{1/3}.                                             \tag{2}
\]

If \(n\ge8\) and \(K\ge2\), then we also have
\[
                         2\lambda^3\le K.                             \tag{3}
\]
For \(\lambda=1\) this follows by hypothesis. For \(1<\lambda\le2\), we have \(u\ge2\) and \(T\ge2\sum_t(n_t-1)=2(m-n)\). Hence \(K\ge2+2n(\lambda-1)\ge2\lambda^3\), since \(\lambda^2+\lambda+1\le7\). If \(\lambda\ge2\), the preceding Cauchy–Schwarz estimate gives \(K\ge(n/2)\lambda^2(\lambda-1)\ge(n/4)\lambda^3\).

## Iteration and polynomial jumps

Put \(Q_i=|G_i|\) and \(V_i=|S_i|(2^i/Q_i)^{1/3}\). At \(i=0\), counting unordered triples inside \(G_0\) gives \(V_0\le6^{1/3}\). For a nonempty \(S_{i+1}\), let \(n=|\pi S_{i+1}|\le |S_i|\). If \(n\ge8\), (3) gives \(V_{i+1}\le V_i\). If \(n\le7\), use \(Q_i\ge2^i\) and (2):
\[
 V_{i+1}\le (2/K_i)^{1/3}|S_{i+1}|
        \le n+(4n^2)^{1/3}<13.
\]
An empty set satisfies the same bound. Induction proves the first assertion.

For the power bound set \(\alpha=(s-1)/(3s-2)\in(0,1/3)\) and choose \(C\) large enough that \(|S_{i_0}|\le C Q_{i_0}^\alpha\) and \(C2^{-\alpha}+2^{1/3} C^{2/3}\le C\). If \(|S_i|\le C Q_i^\alpha\), divide (2) by \(Q_{i+1}^{\alpha}\). The result is bounded above by
\[
 C K_i^{-\alpha}+2^{1/3}C^{2/3}Q_i^{-\alpha/3}K_i^{1/3-\alpha}
 \le C2^{-\alpha}+2^{1/3}C^{2/3}.
\]
The last inequality uses \(K_i\le Q_i^{s-1}\) and \((s-1)(1/3-\alpha)=\alpha/3\). This completes the induction.

The obstruction relies on modular uniqueness at *every* selected quotient. Equal residues of integer triple sums can differ by nonzero multiples of the modulus, so (1) cannot be applied directly to the projections of a general integer sequence.

## Cost of approximate modular uniqueness

The same signed labels give a quantitative bound when triple sums in \(G\) may collide. For each \(z\in G\) let \(r_3(z)\) count the distinct unordered three-term multisets drawn from \(S\) with sum \(z\), and let \(E=\sum_z\binom{r_3(z)}2\). With the notation above, set
\[
 L_r=n_r\bigl(T-n_r(n_r-1)/2\bigr),\qquad L=\sum_r L_r .
\]
There are exactly \(L_r\) signed signatures of the two forms used in (1), prior to identifying equal group elements. Cauchy–Schwarz on their \(K\) possible outputs gives at least \((L_r^2/K-L_r)/2\) unordered pairs of distinct signatures with a common output.

Every such pair gives the positive triple-sum collision \(\{a,x,y'\},\{a',x',y\}\). The two multisets are distinct: equality would force \(y=y'\) and equality of the positive pairs, precisely as in the proof of (1). A single unordered collision between positive multisets has at most nine preimages in the signed-pair count. Order its two multisets by any fixed total order, choose one distinguished term from each, and interchange the two distinguished terms to reconstruct the signed pair; at most \(3\cdot3\) choices occur. Distinct output residues cannot duplicate a signed pair. Consequently
\[
 18E\ge K^{-1}\sum_r L_r^2-L\ge L^2/(nK)-L.
\]
Because \(L_r\ge n_r T/2\), if \(m\ge2n\) then \(L\ge mT/2\ge m^3/(4n)\). Thus whenever \(m\ge2n\) and \(m^3\ge8Kn^2\), every such set satisfies
\[
 E\ge \frac{m^6}{576 K n^3}.
\]
If a projected set has size at most a constant multiple of \(|H|^{1/3}\), its lift has size at least a fixed positive multiple of \(|G|^{1/3}\), and \(m\ge2n\), this forces \(E\gg m^3\) for all sufficiently large \(|H|\). This is a bound on pairs of colliding signatures; it does not assume a uniform maximum number of representations of each group element.

## Ordinary integer lifts, including carries

Let \(Q_0,Q_1,\ldots\) be positive integers with \(Q_{i+1}=K_i Q_i\) and every \(K_i\ge2\). Let \(P_i\subset[0,Q_i)\cap\mathbb Z\) be an ordinary integer B₃ set. Suppose that reducing all elements of \(P_{i+1}\) modulo \(Q_i\) gives residues belonging to \(P_i\). No modular triple-sum uniqueness is assumed. Then
\[
 |P_i|\le (59+i)(Q_i/2^i)^{1/3}.
\]
The proof only uses (1) with \(K\) replaced by \(3K\). Indeed, take \(P=P_{i+1}\) and sort it into fibers modulo \(Q_i\). Every reduced signed sum from (1), as well as every original integer in the specified fiber, lies in the interval \([1-Q_{i+1},2Q_{i+1}-2]\). A single congruence class modulo \(Q_i\) contributes at most \(3K_i\) integers in this interval. The disjointness argument in (1) applies in the integers.

Write \(m=|P|\), \(n=|P\bmod Q_i|\), \(\lambda=m/n\), and \(K=K_i\) when \(P\) is nonempty. If \(K=2\), every fiber has at most two elements. Every double fiber yields an ordered pair of elements of \(P\) differing by exactly \(Q_i\). Ordinary pair-sum uniqueness implies uniqueness of each positive difference, so there is at most one double fiber; in particular \(m\le n+1\).

For \(K\ge3\) and \(n\ge35\), we claim \(2\lambda^3\le K\). This holds when \(\lambda\le8/7\) because \(2(8/7)^3<3\). If \(8/7\le\lambda\le2\), use \(3K\ge2+2n(\lambda-1)\) from the modified (1) and
\[
 (3\lambda^3-1)/(\lambda-1)=3(\lambda^2+\lambda+1)+2/(\lambda-1)\le35.
\]
For \(\lambda\ge2\), the preceding Cauchy–Schwarz bound gives \(3K\ge(n/4)\lambda^3\). If instead \(n\le34\), the modified (2) gives \((2/K)^{1/3}m\le n+(12n^2)^{1/3}<59\).

Put \(W_i=|P_i|(2^i/Q_i)^{1/3}\). At depth zero, each of the \(\binom{|P_0|+2}{3}\) sums lies between 0 and \(3Q_0-3\), so \(W_0\le18^{1/3}<59\). The three cases above give \(W_{i+1}\le W_i+1\) when \(K=2\), \(W_{i+1}\le W_i\) when \(K\ge3,n\ge35\), and \(W_{i+1}<59\) otherwise. The claimed bound follows. The same polynomial-jump proof works with \(6^{1/3}\) replacing \(2^{1/3}\), retaining exponent \((s-1)/(3s-2)\).

There are examples with \(W_i\) growing linearly. In the dyadic tower, take \(P_i=(\{0\}\cup\{4^j:j\ge0\})\cap[0,2^i)\). Base-four expansion makes this an integer B₃ set: a triple uses each nonzero digit at most three times, hence has no carry and uniquely determines all three terms, including the number of zeros. Reduction modulo \(2^i\) keeps every lower power of four and sends each higher one to zero. Here \(W_i\asymp i\).

The results also apply when \(P_i\) varies completely independently across levels, subject only to the indicated containment under reduction. An arbitrary putative critical integer sequence can introduce new residue representatives at every level, so the compatibility hypothesis is a real restriction.
