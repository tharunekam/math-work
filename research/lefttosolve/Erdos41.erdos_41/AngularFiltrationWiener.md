# A conditional Wiener limit at every angular resolution

Let \(0\le a_1<a_2<\cdots\) be an ordinary integer \(B_h\) row, \(h\ge2\), with \(a_i\le D i^h\). Uniformly bounded finite rows suffice. Use ranks \(M<i\le N\) with \(L=\sum_{i=M+1}^N1/i\to\infty\), \(M\ge1\). Give site \(i\) the complex increment \(c_i e(a_i\theta)\), where \(e(u)=\exp(2\pi i u)\) and \(|c_i|=(iL)^{-1/2}\). Use linear interpolation in clock \(s_r=L^{-1}\sum_{M<i\le r}1/i\), and call this path \(X(\theta)\). Let \(p=2h\). For any integer \(M\le r\le N\), reveal the first \(k_r=\lfloor h\log_2 r\rfloor\) binary digits of Haar \(\theta\) on the circle. A common deterministic origin for these nested binary intervals can vary with the input row.

Write \(\mathcal F_r\) for the revealed sigma field. For a path \(x\), define \(\Phi_t(x)\) to be the law of the path agreeing with \(x\) through \(t\) and then continuing from \(x(t)\) by an independent standard proper complex Brownian motion. All Wasserstein distances here use the supremum norm. Then

\[
 \max_{M\le r\le N}
 W_p\big(\mathcal L(X\mid\mathcal F_r),\Phi_{s_r}(X)\big)
 \ \xrightarrow{\mathbb P}\ 0. \tag{1}
\]

The approximating frozen past on the right is the actual unobserved Fourier path evaluated at the original angle. It can equivalently be replaced by its conditional expectation, as a path, through the cut: coordinatewise conditional averaging is a contraction against the frozen point when the left side is close. In particular (1) holds at any angular stopping rank, without requiring an a priori limit for its clock time. Its scope is typical angular samples, in probability; specially chosen exceptional arcs are the subject of the separate all-center estimates.

For \(h=3\) the same conclusion holds jointly for \(X(\theta)\) and \(X(2\theta)\), with separate deterministic coefficient phases, using two independent complex Brownian continuations. More generally fixed integer multipliers with pairwise distinct reduced absolute ratios \(m:n\), \(m+n\le h\), work jointly, with independent lanes. The multipliers are fixed in this angular-resolution version. This yields a finite branching law: copy all revealed digits at each fixed clock cut, continue the digits independently along the finitely many child branches until their next cut, and evaluate the Fourier paths at all final angles. The limit is the Brownian tree with a shared path at each common ancestral cut and independent Wiener increments afterwards. Joint convergence of the finite leaf paths holds in \(W_p\).

### Covariance under a random separation

The quantitative input concerns just the deterministic integer row. If \(j>i\), the \(j-i+1\) sites from \(i\) through \(j\) have \(\binom{j-i+h}{h}\ge1+(j-i)^h/h!\) different \(h\)-sums in an interval with at most \(h(a_j-a_i)+1\) integers. Thus
\[
 a_j-a_i\ge (j-i)^h/(h\,h!).
\]
Let two independent shifts \(U,V\) be uniform on a common interval of length \(1/q\), \(q=2^{k_r}\). For a rank segment \(J\subset(r,N]\) and arbitrary complex \(|b_i|\le1/i\), the triangular difference of the shifts gives
\[
 \mathbb E\left|\sum_{i\in J} b_i e(a_i(U-V))\right|^2
 \le C_h r\sum_{i>r}i^{-2}\le C_h,\qquad
 C_h=3+2(hh!)^2/(2h-1).                                    \tag{2}
\]
For a nonzero frequency difference the squared sinc kernel is at most \(\min(1,q^2/|a_i-a_j|^2)\). Its row sums, including frequency zero, are at most \(C_h r\): count both directions up to rank separation \(r\), then sum the decreasing power \(d^{-2h}\) by its integral from \(r\). The symmetric matrix bound follows from \(2|b_ib_j|\le|b_i|^2+|b_j|^2\). Replacing \(a_i\) by any fixed nonzero integer multiple preserves the bound.

For \(i\le r\) and \(|u|\le C/r^h\), the sum of \(|e(a_i u)-1|/i\) is \(O_{C,D,h}(1)\), since \(\sum_{i\le r} i^{h-1}\le r^h\). The same result with the phase difference squared holds using \(2h-1\). Thus divided by \(L\) the coefficients of the low ranks at points in the same such arc have asymptotically identical Gram matrices, and (2) makes the high-rank cross covariance of two independent shifted replicas vanish in probability. These estimates apply to every fixed finite collection of rank-time step tests.

### Quenched continuation at one resolution

First consider just the high part \(Y_r=X-X_{\cdot\wedge s_r}\), zero before the cut. Fix \(r\) varying with the input so that \(s_r\to t\) along a subsequence. Center the shift interval above at zero and take an additional independent Haar center \(\theta\). Conditional on the shifts, apply the deterministic-coefficient octave CLT to the two high replicas at \(\theta+U\) and \(\theta+V\). For any finite linear combination of increments the combined coefficients on a lane remain bounded by a fixed multiple of \((iL)^{-1/2}\). The preceding rank spread and the cubic or \(h\)-power cap place all ranks in any one physical octave in a bounded number of rank octaves, so its maximum coefficient energy is \(O_{h,D}(1/L)\). Omitting a bounded number of initial frequencies, including zero, costs \(o(1)\). Their Gram matrices converge in probability over shifts to those of two independent Brownian tails by (2). The deterministic CLT therefore applies along almost-sure subsubsequences, proving the unconditional joint limit. Path tightness and marginal \(p\)-moment uniform integrability follow from the full-circle path theorem. For multiple multiplier lanes, combine replicas on each lane before using the [joint direction result](SharpFourierDirections.md); distinct lanes have only boundedly many overlapping frequencies. No independence of shifts between different multiplier lanes within a replica is required.

For a bounded Lipschitz path test \(f\), the sliding-interval average of \(f(Y_r)\) thus has variance tending to zero: its second moment integrates precisely these two replicas (apply the argument separately to real and imaginary parts). Its mean converges to the independent Brownian-tail expectation. The same holds for any interval of comparable width, with constants uniform for fixed width ratios. To transfer to the individual fixed-grid cells of width \(1/q\), use that the normalized integral of a bounded function differs by at most \(2q\|f\|_\infty|u|\) when its interval is translated by \(u\). Whenever a cell average has a fixed positive error, a fixed positive proportion of its neighborhood of centers shares at least half that error. The neighborhoods of the equally spaced grid centers can be chosen disjoint. The proportion of bad grid cells consequently vanishes, uniformly in grid origin. This supplies conditional convergence in probability for high-part test integrals. A countable convergence-determining family, together with tightness of the random conditional laws, gives weak convergence in probability. Tightness follows by Markov from global path tightness. Conditional \(p\)-power tails vanish in probability on sending the truncation to infinity by the full-circle uniform integrability and Markov. This upgrades the fixed-cut assertion to \(W_p\) for the high part.

For the low part, its expected conditional \(p\)-th moment of the path difference between two independent samples from the same grid cell tends to zero. Here is a transfer that does not assume grid position independent of the shifts. If \(I\) denotes a cell of length \(\ell\), integrate its two sampled points with normalized total density \(1/\ell\) on \(I^2\), then sum over all cells. This is bounded by integration over all \(\theta\) and displacements \(|u|\le\ell\) with the same density. For each \(u\), the difference of the two low polynomials has total coefficient energy at most \(C_{h,D}/L\) by the squared low-phase estimate. The full-circle \(B_h\) maximal-moment bound makes the integrated \(p\)-th power \(O_{h,D}(L^{-h})\). This also works simultaneously over finitely many fixed multiplier lanes. Condition on the actual cell and couple a second sample's high part with an independent Brownian continuation by the conditional high-part distance. Its low part differs in conditional mean cost from the actual first sample's stopped path by a quantity tending to zero in probability. Triangle inequality proves (1) at this fixed cut.

### Uniformity over the entire nested filtration

Set \(r(t)=\max\{r:s_r\le t\}\). The clock mesh tends to zero. For every real bounded Lipschitz path test \(f\) consider the bounded martingale
\[
 M_n(t)=\mathbb E[f(X)\mid\mathcal F_{r(t)}].
\]
On any fixed time grid its joint law with \(X\) tends to that of \(\big(\Phi_t(W)f,W\big)\), by the fixed-cut estimate, the full path CLT, and continuity of Brownian continuation in its cut and initial path. Here \(\mu f\) denotes integration. The limiting bounded martingale \(\Phi_t(W)f\) has fourth increment bounded by \(C\|f\|_{\rm Lip}^4|t-s|^2\). Indeed, use independent Brownian increments on \([s,t]\) and the same increments after \(t\), apply Lipschitz continuity and the fourth-moment maximal bound for Brownian motion on \([s,t]\). For a fixed grid of \(K\) equal clock intervals, Doob's fourth-moment inequality on each interval bounds the probability that any martingale increment inside it exceeds \(\eta\). Passing first to the limit in \(n\) at the grid boundaries (all martingales are bounded) and summing gives at most \(C_f/(K\eta^4)\). Meanwhile \(t\mapsto\Phi_t(X)f\) has asymptotically vanishing modulus at fine mesh: couple the two continuations with identical post-cutoff increments and use the modulus of \(X\) and that of Brownian motion. It follows that
\[
 \sup_t |M_n(t)-\Phi_t(X)f|\longrightarrow0\quad\hbox{in probability}.
\]

Finally, for any compact path set \(K\), the conditional probability of \(X\notin K\) is a nonnegative martingale, so its supremum exceeds \(\eta\) with probability at most \(\mathbb P(X\notin K)/\eta\). Choose compact sets from full-circle tightness. Likewise the supremum of the conditional tail integral of \(\|X\|^p1_{\|X\|>B}\) has a negligible probability of exceeding \(\eta\) as \(B\to\infty\), by Doob's weak (1,1) inequality and full-circle uniform integrability. The continuation laws have the same two uniform tightness properties in probability: on a compact set of initial trajectories the stopped splices with Brownian paths in a compact set form a compact family, and the \(p\)-tails follow from \(\|X\|+\|W\|\). A finite net of bounded Lipschitz tests on these compact sets gives uniform weak distance convergence. Truncating \(p\)-cost and then removing the cutoff gives (1). Equivalently, these compactness and moment-tail conditions make the relevant families uniformly relatively compact in \(W_p\), on sets of probability arbitrarily near one.

For a finite Brownian tree, at each split take fresh uniform angles in the revealed dyadic cell. Every sampled branch angle has Haar marginal. Bad conditional estimates from (1) have vanishing probability simultaneously on all nodes by a finite union bound. The low-part comparison gives a common past up to an error going to zero in probability. Conditional high parts are independent draws by construction. Induction over the finitely many levels, using continuity of Brownian continuation and bounded Lipschitz tests, gives the claimed joint law; the finite collection of marginal full-circle path moments supplies \(W_p\). This describes typical angular conditional laws. It gives a necessary stochastic property for bounded-cubic \(B_3\) rows, without establishing whether such an infinite row exists.

### A converse on an infinite row

For a fixed infinite ordinary \(B_h\) row, (1) for all moving rank windows is equivalent to \(\sup_i a_i/i^h<\infty\). It suffices to test the single complex endpoint, the final dyadic cell and positive weights \(c_i=1/\sqrt{iL}\). In fact one can use the single deterministic criterion
\[
 \mathbb E\big|X(1)-\mathbb E[X(1)\mid\mathcal F_N]\big|^2\to0
 \qquad\text{whenever }\log(N/M)\to\infty.                       \tag{3}
\]
Under the power cap the two-sample low-part bound at the final rank gives an error of order \(O_{h,D}(1/L)\) in (3). Conversely, if \(K=a_M/M^h\to\infty\) along a subsequence, take \(N=\lfloor M K^{1/(2h)}\rfloor\). This is available on the fixed infinite row; a changing finite row that ends at the expensive rank need not have the necessary later sites. Now \(L\to\infty\) and all frequencies in the window are at least \(B=a_M\). For \(q=2^{k_N}\le N^h\) we have \(q/B\le K^{-1/2}\).

Projection of any polynomial supported on integer frequencies \(a\ge B\ge2q\) onto the \(q\) equal angular cells has squared norm at most \(2q/B\) times its full-circle squared norm. To see this, average each character: its coefficient on cell index \(j\) is \(e(aj/q)\) times a phase independent of \(j\) and the sinc multiplier \(\sin(\pi a/q)/(\pi a/q)\). Group by residues modulo \(q\), use discrete Parseval and apply Cauchy in each residue. For its first occurring positive integer \(a_0\ge B\),
\[
 \sum_{k\ge0}\frac{q^2}{(a_0+kq)^2}
 \le\frac{q^2}{B^2}+\frac qB\le\frac{2q}B .
\]
Thus the left side of (3) tends to **one** on these windows. Even conditional convergence in probability to the actual endpoint would imply (3): two independent samples in the same cell have expected squared difference equal to twice the expression in (3), and their fourth powers are bounded uniformly by the \(B_2\) pairing estimate. The conclusion also applies for any fixed nonzero angular multiplier, changing constants. It handles arbitrarily slowly growing prices and does not assume any comparison of \(L\) with \(\log M\).

For \(h=3\), a counterexample to the original zero-liminf assertion exists exactly when some infinite ordinary \(B_3\) row obeys (3), or equivalently the full simultaneous stopped two-lane continuation law above. This is a reformulation with an adaptive physical-angle observable. A proof that (3) fails on every such row remains open.

The [finite arithmetic check](verify_angular_filtration.py) verifies the rank-spread, row-sum, weighted high-part and low-shift estimates on four actual \(B_h\) rows, including the 20-site cubic row. It also checks a quantitative form of the sliding-to-grid step over 61,440 binary patterns and grid-origin choices. For \(\|f\|_\infty\le C\) and \(|m|\le C\), writing \(S(x)\) for its sliding average on the interval of width \(\ell\) centered at \(x\), that inequality is \(q^{-1}\sum_{\rm grid}|S(c)-m|^3\le8C\int|S(x)-m|^2dx\): a grid error \(b\) persists at size at least \(b/2\) within distance \(b\ell/(4C)\), and these neighborhoods are disjoint. The exact rational [receipt](receipts/angular-filtration.json) concerns those finite computations. The conditional limit and equivalence are paper theorems. The martingale bounds used above are [Doob's weak and strong maximal inequalities, §2.4](https://www.statslab.cam.ac.uk/~jrn10/Lectures/ap.pdf#page=15).

### An equivalent bounded test that sees only positive gaps

For \(h\ge3\), (3) for every moving window can be replaced by the same mean-square prediction test for the single bounded real observable
\[
 B(\theta)=\frac{|X(1,\theta)|^2}{1+|X(1,\theta)|^2}.
\]
This test is invariant under every common integer translation of the frequencies in a window, and its boundedness allows ordinary convergence in probability of its prediction error. If \(\sup_i a_i/i^h=\infty\), there are moving windows with \(L\to\infty\) for which
\[
 \liminf\mathbb E\big(B-\mathbb E[B\mid\mathcal F_N]\big)^2
 \ \ge\frac{1}{8\cdot17^4}.
\]
For the unbounded intensity \(Y=|X(1)|^2\) the corresponding lower bound is \(1/2\). This latter mean-square characterization holds already for \(h=2\). The coefficient phases may be arbitrary.

Indeed, if the prices are unbounded, there are dyadic \(r\to\infty\) with \(a_{2r}-a_r=K r^h\), \(K\to\infty\). Otherwise summing the capped dyadic increments gives a global power cap. Set \(T=\min(K^{1/(2h)},\sqrt r)\), \(M=\lfloor r/T\rfloor\), \(N=\lfloor rT\rfloor\), and \(q=2^{k_N}\). The two groups \(M<i\le r\) and \(2r\le j\le N\) each carry harmonic energy tending to \(1/2\) because \(L=2\log T+o(1)\). All their cross gaps have absolute value at least \(b=K r^h\), whereas \(q/b\le K^{-1/2}\).

Let \(G\) consist just of the cross terms of \(Y\) between these two groups, in both orders. The nonzero gap labels of a \(B_2\) row have unique ordered representations, so this is an orthogonal Fourier component of \(Y\) on the circle. Its squared norm \(E\) is twice the product of the group energies, tending to \(1/2\). The preceding cell-projection estimate, counting both signs of the high frequencies, gives \(\|P_qG\|_2^2\le (4q/b)E\) for \(b\ge2q\). Since \(\|Y\|_2\le\sqrt2\), duality against \(G/\sqrt E\) proves
\[
 \|(I-P_q)Y\|_2\ge \sqrt E-\sqrt{8q/b}.
\]
In particular a coherent cancellation from the other frequencies after cell projection cannot remove this lower bound.

Take independent angular samples in the same revealed cell and write \(Y,Y'\) for their intensities. Their expected squared discrepancy is twice the prediction error for \(Y\), hence has lower limit at least one. For \(h\ge3\), the full-circle triple pairing bound gives \(\mathbb E Y^3\le6\) for each sample. The contribution to squared discrepancy from \(\max(Y,Y')>16\) is at most \(\mathbb E(Y^3+(Y')^3)/16\le3/4\). On the complementary event,
\[
 |B-B'|=|Y-Y'|/[(1+Y)(1+Y')]\ge |Y-Y'|/17^2.
\]
The half-discrepancy identity proves the displayed bounded lower bound. Conversely, under the cap the same-cell fourth moment of the endpoint difference is \(O_{D,h}(L^{-2})\) by the low-phase argument. Applying Cauchy to \(|Y-Y'|\le |X-X'|(|X|+|X'|)\) gives \(O_{D,h}(1/L)\) for the mean-square intensity prediction error, and the bounded test is 1-Lipschitz in \(Y\).

The deterministic cubic rank-extraction step in the last argument is kernel-verified in [DyadicGapWindow.lean](DyadicGapWindow.lean). `separated_rectangle` supplies the late cross-gap rectangle for any target dyadic width, height multiplier and starting scale. The [pinned receipt](receipts/dyadic-gap-window-kernel.json) covers this arithmetic step.
