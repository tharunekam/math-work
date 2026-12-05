# A finite-surplus comparison and an exact nonzero linear cutoff slope at negative physical tilts

Fix \(0<A<1\), let \(a=-A\), \(\lambda=1/(1+A)\), and write \(F_g(a)=F_{k,k+g,n}(an)\) at integral \(g\ge0\), with the transposed queue providing its rational continuation in \(g\). For each fixed \(g\ge0\), uniformly over \(n\ge k\),
\[
            F_g(a)/F_0(a)\asymp_{A,g}
               \prod_{i=1}^k\frac{i+g}{i+\lambda g}
               \asymp_{A,g} k^{(1-\lambda)g}. \tag{1}
\]
Constants are uniform on compact subsets of the stated real-parameter ranges. In the global cutoff representation from the first birth, write the complete physical cutoff factor as \(H(q)=(1-q)^{k-1}(1-aq)Z(q)\), so it includes the beta's right-endpoint factor. Then
\[
                      -H'(0)/H(0)\asymp_A k. \tag{2}
\]
This is the full, interacting physical slope. The sign and order hold at every real negative center in the interval, including on the square and on closing positive surpluses in the other dimension. The argument gives a bounded-fluctuation comparison on the real axis; it does not assert an estimate on the signed path measure at complex spectral price.

## Tilted death counts in the transposed queue

Use horizon side \(n\), so changing \(g\) changes only the price vector from \(an/i\) to \(an/(i+g)\). Condition first on the path of event types at \(g=0\); its negative exponential weighting defines the real tilted path law \(\mathbb P_0\). Write \(D_i\) for its number of deaths at stage \(i\). For every fixed \(\theta>0\),
\[
          \mathbb E_0\exp\!\left(\theta\sum_{i=1}^k D_i/i\right)\le C_{A,\theta}. \tag{3}
\]
For a proof let \(h_i(q)\) be the continuation transform at stage \(i\) from \(q\) currently alive tags, without an additional immediate birth. Removing the current stage's gap entirely gives \(h_i(q-1)\le h_{i+1}(q)\) for \(i<k\): with the same independent lifetimes and later gaps the positive reward increases with the duration inserted in the earlier, higher-price stage. The exponent has negative sign. At any stage \(j\), a single extra tag has
\[
              h_j(v+1)/h_j(v)\ge c_A(j/k)^A.
\]
At fixed gaps the fresh tag is independent and its law may be integrated inside the probability tilted by the rewards of the old and future tags. The remaining gap marginal after integrating those tags is a product exponential law reweighted by a nonincreasing function of each gap. This monotonicity follows from the decreasing prices, by the nonnegative sum of lifetime minima representation. Consequently every finite gap's mean is at most its untilted value \(1/(n-l)\). If \(n\ge2k\), the expected additional positive reward is bounded by \(\sum_{l=j}^k n/[l(n-l)]\le\log(k/j)+C\), using the partial fractions \(1/l+1/(n-l)\). If \(k\le n<2k\), apply this sum only up to \(k/2\) and use at most four times the fresh tag's mean full lifetime beyond that point. Thus the same upper bound holds in all cases. Jensen for the extra tag's negative transform proves the displayed ratio.

At any nonempty state \((i,q)\) with \(i\le k/2\), the two next-event odds under \(\mathbb P_0\), death divided by horizon, are exactly \(q h_i(q-1)/[(n-i)h_{i+1}(q+1)]\). By the last bounds these are at most \(d_i=C_A(i/k)^{1-A}\), since \(q\le i\). Therefore \(D_i\) given its entry state is stochastically dominated by a geometric variable on the nonnegative integers with mean \(d_i\). On these stages \(d_i(e^{\theta/i}-1)\le1/2\) for all sufficiently large \(k\): choose the large indices first by their uniform bound on \(d_i\), and then the finitely many small indices by \(d_i\to0\). Its conditional exponential moment has logarithm at most \(2d_i(e^{\theta/i}-1)\). Sum these bounds by successive conditionings. The sum is bounded by \(C\sum_{i\le k/2}(i/k)^{1-A}/i\le C_A\). For the remaining stages, \(\sum D_i/i\le2\) deterministically since there are only \(k\) total deaths. Bounded remaining ranks may use the trivial \(\sum_iD_i/i\le k\). This proves (3).

## Pathwise deterministic factor and bounded correction

A positive-population hold in state \((i,q)\) on the transposed path has normalized scale \(b_{iq}=nq/[i(n-i+q)]\le1\). At surplus parameter \(t\), its integrated negative transform, relative to the zero-surplus one, is
\[
 R_{iq}(t)=\frac{(i+t)(1+A b_{iq})}{i+t+A i b_{iq}},\qquad
 R_{ii}(t)=\frac{i+t}{i+\lambda t}.
\]
Each stage has at least one positive-population hold, and after its first there are at most \(D_i\) further positive holds. For fixed real \(t\ge0\),
\[
 |\log R_{iq}(t)|\le C_{A,t}/i,
 \quad |\log R_{iq}(t)-\log R_{ii}(t)|\le C_{A,t}(1-b_{iq})/i,
 \quad 1-b_{iq}\le(i-q)/i.
\]
The first two estimates follow by writing \(\log R=\log(1+t/i)-\log(1+t/[i(1+A b)])\) and differentiating in \(b\). They hold as well for any fixed \(-2<t<0\) on stages \(i\ge2\), with a constant depending on its distance from \(-2\). At the first hold of stage \(i\), \(i-q\) equals the number of all preceding deaths. Thus the path's log correction beyond one deterministic \(R_{ii}\) factor per stage is bounded in modulus by
\[
 C_{A,t}\left(\sum_i D_i/i+\sum_i i^{-2}\sum_{j<i}D_j\right)
                  \le C'_{A,t}\sum_i D_i/i.
\]
Finite two-sided bounds after taking \(\mathbb P_0\)-expectations follow from (3) and Jensen. The event probabilities of the original untilted path are independent of the price parameter; the tilted path measure has already integrated the independent holding exponentials. This proves the first comparison in (1). The second follows by logs and summability of \(1/i^2\), or the gamma ratio.

## The global physical Mellin residue

Here \(J=0\), so \(Z(q)\) and hence \(H(q)\) are independent of the surplus. For every real \(t>0\) the exact relation is
\[
 M(s)=\int_0^1q^{s-1}H(q)dq=\lambda^{-k-1}B(t,k)F_t(a),
                                  \qquad s=\lambda t. \tag{4}
\]
The order-statistic density behind the cutoff representation holds for continuous \(t>0\) as well: change from the independent chronological exponential spacings to the ordered exponentiated coordinates. Their joint density is proportional to the final coordinate to power \(t-1\), with the other coordinates ordered uniform above it. The transposed physical recursion agrees for positive integer \(t\); the finite path integrations on both orientations are rational in \(t\), giving equality for all positive real \(t\).

In each transposed path, every occupied hold's possible pole in \(t\) is \(-i-A i b_{iq}\). Here \(i b_{iq}=nq/(n-i+q)\ge1\). Since every stage includes at least one occupied hold, numerator factors \(t+i\) cancel the beta poles at \(t=-1,\ldots,-k+1\) path by path in (4), even in pole-collision cases. The unique pole nearest to the right of the remaining negative pole set is at \(t=-1-A\), from the deterministic first state \((1,1)\). This is a simple pole; the later ones are at \(t\le-2-A\). The pole at \(t=0\) is the constant term of the cutoff. To evaluate the first residue remove the deterministic first hold, writing \(F_t(a)=(t+1)/(t+1+A)\,I_t(a)\). Then \(I_{-1-A}(a)>0\): all the remaining denominators have \(i+t>0\) for \(i\ge2\). By the same path comparison on those stages,
\[
 I_{-1-A}(a)/F_0(a)\asymp_A \prod_{i=2}^k(i-1-A)/(i-1)\asymp_A k^{-A}.
\]
The first unperturbed hold has constant factor \(\lambda\), so omitting it only changes this comparison by a fixed factor. For \(k\ge2\), \(B(-1-A,k)>0\) and is comparable to \(k^{1+A}\), by its gamma product. At the first pole \(s=-1\), (4) consequently has residue \(-\lambda^{-k} A B(-1-A,k) I_{-1-A}(a)\), whereas its residue at zero is \(\lambda^{-k}F_0(a)\).

For fixed rank these rational Mellin residues really are the constant and linear terms of the cutoff function: \(M(s)\) is strictly proper, and each partial fraction \((s+\gamma)^{-r}\) has inverse Mellin function \(q^\gamma(-\log q)^{r-1}/(r-1)!\). Uniqueness follows on \((0,1)\) from integrable moments, and continuity there identifies the cutoff pointwise. The next real exponents are at least \(1+\lambda\); multiplicities only add finite log powers. This gives
\[
 -H'(0)/H(0)= A B(-1-A,k) I_{-1-A}(a)/F_0(a)\asymp_A k
\]
for \(k\ge2\). At \(k=1\), \(H(q)=1+Aq\) and the slope has the opposite sign; (2) is an assertion at \(k\ge2\) and in particular as \(k\to\infty\).
