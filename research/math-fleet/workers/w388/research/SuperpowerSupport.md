# Superlinear-power covers require prime rows outside every half-dimensional sieve

Fix a set \(P\) of primes whose local product satisfies
\[
 \prod_{u\leq p<v,\ p\in P}(1-1/p)^{-1}
 \leq (\log v/\log u)^{1/2}(1+A/\log u).
\]
Let \(\eta>0\). There exist \(a,c>0\), depending only on \(\eta,A\), such that the following holds for all large \(x\). Suppose one residue at each prime in \(S\subseteq\{p:p\leq x\}\) covers an interval of length \(y\geq x^{1+\eta}\). Then
\[
 \sum_{\substack{q\in S\setminus P\\x^a<q\leq x}}1/q\ \geq c. \tag{1}
\]
This applies to each subcollection of rows which by itself covers the interval, including an inclusion-minimal subcollection. Thus every hypothetical superlinear-power value of the actual unrestricted Erdős 687(i) function forces positive harmonic mass on the other side of every fixed split into half-dimensional prime families, even if all small primes and their residues are unrestricted. With any fixed modulus \(M\), this applies to the complement of every union of at most half of the reduced residue classes. It gives a necessary condition for a cover of this length. The existence or impossibility of such intervals remains open.

## Proof

Decrease \(\eta\) to at most \(1/2\). Set \(w=x^a\). Use all primes up to \(w\) and all members of \(P\) between \(w\) and \(x\) for the preliminary sieve. Keep the prescribed rows whenever present and choose arbitrary rows for missing primes. Let \(V\) denote the product of the survival factors for this preliminary sieve. Mertens's theorem for the full set of primes gives \(V\gg 1/\log x\).

Give the small-prime fundamental-lemma sieve level \(D_0=x^{\eta/4}\), and the half-dimensional sieve on the disjoint upper-prime family level \(D_1=x^{1+\eta/2}\). Write \(I_i^-\leq I_i\leq I_i^+\) for the lower weight, true local sieve indicator and upper weight of group \(i\), with \(I_i^+\geq0\). Pointwise the lower product is
\[
 I_0I_1 \geq I_0^-I_1^+ + I_0^+I_1^- - I_0^+I_1^+ .
\]
Replacing the lower indicators on the right by the true ones increases it; the ensuing difference is \((I_0^+-I_0)(I_1^+-I_1)\geq0\). The main terms of the small-prime upper and lower sieves are \(V_0(1+O(e(u)))\) where \(u=(\eta/4)/a\) and \(e(u)\to0\). For the upper-prime group the lower main coefficient is at least \(\tfrac12\sqrt{\eta/2}-o(1)\) times \(V_1\); the upper coefficient is at most \((2+o(1))V_1\). Thus the combined lower main term is at least \(c_\eta yV\) for \(a\) sufficiently small. Since the two prime stocks are disjoint, each product divisor has exactly one decomposition into the two stocks. Each CRT residue count has discrepancy at most one and each individual sieve weight has absolute value at most one. The three product errors together are at most \(3D_0D_1=O(x^{1+3\eta/4})=o(yV)\). This leaves at least \(c'_\eta yV\) integers. [Friedlander–Iwaniec, *Hyperbolic prime number theorem*, Appendix B](https://doi.org/10.1007/s11511-009-0033-z), [Kurlberg–Lester–Rosenzweig, §2.1, fundamental lemma with bounded weights](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3CCB969E058792C1803466AE0EF29136/S2050509423000336a.pdf).

Each remaining prime \(q\) belongs to the sum (1). Its selected row has at most \(1+H\) consecutive progression indices, \(H=y/q\geq x^\eta\). Sieve these indices by the preliminary primes up to \(v=\min(x,H^{1/4})\). All those primes are coprime to \(q\), so each excludes exactly one class in the parameter. The ordinary uniform upper sieve at level \(v^2\leq H^{1/2}\) bounds the survivors by \(CH V(v)+O(\sqrt H)\), with \(V(v)\) the truncated preliminary product. As \(v\geq \min(x,x^{\eta/4})\geq w\), all factors between \(v\) and \(x\) come from \(P\), and hence \(V(v)/V\ll_{\eta,A}1\). The individual error is absorbed because \(V\gg1/\log x\) and \(H\geq x^\eta\). Every surviving integer belongs to at least one remaining selected row, so \(c'_\eta yV\leq C_{\eta,A}yV\sum_q1/q\), proving (1). Any fixed changes in strict cutoff endpoints are absorbed into the constants.

More generally, the same argument works with a sieve family of dimension \(\kappa\) whenever its lower beta-sieve coefficient is positive at some level ratio \(s<1+\eta\). One first assigns the remaining positive fraction of the available level to the small-prime stock, then repeats the quotient upper bound. The explicit half-dimensional statement above uses only the quoted formulas.

## Small arbitrary primes in the subcritical two-sided comparison

There is a corresponding extension of the uniform bound \(j(m)\asymp k\,m/\varphi(m)\) for \(k=\omega(m)\) when the primes dividing \(m\) above \(w=w(k)\) satisfy a uniform local product bound of dimension \(\kappa<1/2\). The smaller primes can be arbitrary. A sufficient growth condition, for any fixed \(\delta>0\), is
\[
 \log(2w)\leq \frac{\log k}{(\log\log k)^{1/(1-\kappa)+\delta}}. \tag{2}
\]
The lower bound is the general theorem of Erdős. For the upper bound put \(y=\lceil C k m/\varphi(m)\rceil\), \(L=\log y\), and \(V_y=\prod_{p\leq y,\ p\mid m}(1-1/p)\). Uniformly \(m/\varphi(m)\ll\log(2k)\), by maximizing the product with the first \(k\) primes, so \(L\sim\log k\). First use small primes \(p\leq w\) with a fundamental-lemma level \(D_0\) satisfying \(\log D_0=o(L)\) and \(\log D_0/\log(2w)\to\infty\). For example take \(\log D_0=\sqrt{L\log(2w)}\). Use the half-dimensional sieve above \(w\) up to \(z=y^{1-\epsilon}\), with \(D_1=y/(L^3D_0)\). For fixed small \(\epsilon>0\), the vector inequality gives the old stock at least \(c\sqrt\epsilon\,yV_y\). Its relative rounding errors vanish. Here the constants of both sieve bounds are uniform in the initial subset of divisors and the cutoff \(w\).

In each dyadic quotient-length band \(H\leq y/q<2H\), the ordinary dimension-one upper sieve using the old primes up to \(H^{1/4}\) gives \(O(HV(H^{1/4}))\) per actual row, with bounded \(H\) handled trivially. For \(H\geq w^4\), only the sparse family separates this product from \(V_y\); summing over the dyadic bands as in [the subcritical comparison](SubcriticalPrimeSupports.md) costs at most \(C\epsilon^{1-\kappa}yV_y+o(yV_y)\). For \(H<w^4\), the full-prime Mertens ratio below \(w\) and the \(\kappa\)-product ratio above it give
\[
  V(H^{1/4})/V_y\ll_A \frac{\log(2w)}{\log(2H)}
                     \left(\frac{L}{\log(2w)}\right)^\kappa .
\]
The total cost of these shorter bands is consequently
\[
 O_A\!\left(yV_y\left(\frac{\log(2w)}{L}\right)^{1-\kappa}
                       (1+\log\log(3w))\right)=o(yV_y)
\]
by (2). Fix \(\epsilon\) so the longer-band loss is less than half the old stock; then choose \(C\) so more than \(k\) sites remain. The at most \(k\) prime factors exceeding \(y\) cannot cover them. Every result in this note uses published analytic sieve inputs and the displayed interval argument; the finite Lean module provides the integer quarter-dimensional summation and deletion step separately.
## A majority of active primes on many outer scales

The constants in (1) depend on the local majorant and so allow the carrier to be chosen *after* seeing the actual cover, separately for each \(x\). Divide the primes into dyadic magnitude bands \(I=[2^j,2^{j+1})\). Write \(T_I=\sum_{p\in I}1/p\) and \(M_I=\sum_{p\in I\cap S}1/p\). In each band select as much active reciprocal mass as possible while staying at or below \(T_I/2\). If the active mass exceeds the budget, adding primes successively until the first overshoot leaves unused budget at most \(2^{-j}\). The resulting finite carrier \(P\) satisfies the half-dimensional local product bound with an absolute constant. For a range \([u,v)\), each complete band contributes at most half the full prime harmonic mass and the two incomplete bands contribute \(O(1/\log u)\) by Chebyshev. The correction from logarithms of the survival factors is \(O(1/u)\), and ordinary quantitative Mertens gives the claimed product bound.

Summing the unused-budget error over all bands meeting \([x^a,x]\) costs \(O(x^{-a})\). The endpoint bands have harmonic mass \(O(1/\log x)\). Thus every such cover satisfies
\[
 \sum_{I\subset[x^a,x]}(M_I-T_I/2)_+\ \geq c_\eta/2
\]
for sufficiently large \(x\). The complete outer bands have total mass at most \(\log(1/a)+o(1)\). Choosing \(\delta_\eta>0\) sufficiently small, the bands with \(M_I>(1/2+\delta_\eta)T_I\) must therefore contribute positive harmonic mass. Each band contributes at most \(O_\eta(1/\log x)\), so there are \(\gg_\eta\log x\) such bands.

There is also a majority-by-count version. Use bands of fixed ratio \(1+d\) with \(0<d<1\). The two incomplete bands are contained in dyadic-sized intervals, giving the same absolute product majorant and the same constants \(a,c_\eta\) for every such fixed \(d\). The geometric sum of rounding errors is now \(O_d(x^{-a})\), which still tends to zero. Choose \(d\) sufficiently small that \((1/2+\delta_\eta)/(1+d)>1/2+\delta_\eta/2\). Since the largest prime in a band is at most \(1+d\) times the smallest, each of the \(\gg_{\eta,d}\log x\) dense bands contains more than this final fraction of all its primes as active rows. The argument measures the actual chosen subcover. Adding unused divisors to its ambient modulus cannot produce the necessary majority.

The exact finite counting implication underlying (1) has a separate native Lean proof in `SupportMass.lean`. Clearing denominators by a common multiple \(Q\), a cover of a list of \(n\) sites with \(q\) times the number of hits of each actual row at most \(K\) gives \(Qn\leq K\sum_q Q/q\). The positive lower bound for the initial stock and the uniform analytic bound \(K\) are the separate primary-sieve inputs above.

## How many dense outer bands are necessary at the known covering scale?

Fix \(0<\kappa<1/2\), \(b>0\) and \(d>1/(1-\kappa)\) such that \(d\kappa<1\). Write \(L=\log x\) and \(w=\exp\{L/(\log L)^d\}\). Every cover of length at least \(x(\log x)^b\) by selected rows at primes up to \(x\) must use more than a \(\kappa\) fraction of the full prime harmonic mass on at least
\[
 \gg_{\kappa,b,d}(\log\log x)^{1-d\kappa}
\]
distinct outer dyadic bands above \(w\), allowing the first band to start at \(w\) and ending the last at \(x\). Discarding the at most two truncated boundary bands changes only an additive constant. For instance, take \(\kappa=1/4\). Every exponent strictly below \(2/3\) is available by taking \(d\) slightly larger than \(4/3\). This applies to actual covers known to exist at all sufficiently large \(x\) for every fixed \(b<1\), by the Ford–Green–Konyagin–Maynard–Tao construction. [Their covering theorem and final repair](https://arxiv.org/abs/1412.5029).

Restrict the covered interval to \(y=\lfloor x(\log x)^b\rfloor\), so \(T=y/x\asymp L^b\). In bands above \(w\), retain active primes up to a \(\kappa\) budget in harmonic mass, as in the half-budget argument above. This carrier satisfies a uniform upper product bound of dimension \(\kappa\). Below \(w\) retain every active row. The dense-prefix proof in this note gives \(\gg yV\) sites surviving this preliminary family, with \(V\) its product of density factors. Every unretained active row has \(q>w\). If \(H=y/q\geq w^4\), its upper-sieved progression has \(\ll (y/q)V(L/\log w)^\kappa\) survivors. If \(T\leq H<w^4\), the ordinary dimension-one product below \(w\) gives the additional factor at most \(C\log w/\log T\). Thus a valid common upper bound, in both ranges, is
\[
 C (y/q)V (L/\log w)^\kappa \log w/\log T .
\]
The ordinary upper sieve at \(H^{1/4}\) may use primes through that cutoff because \(H^{1/4}\leq y^{1/4}\), below the preliminary sieve's initial threshold \(y^{1-\epsilon}\); after extending that preliminary sieve, further removals only decrease progression occupancy. Its rounding error \(O(\sqrt H)\) is absorbed against \(H V(H^{1/4})\gg H/\log(2H)\), uniformly even in the shortest bands.

For the cover to hit the preliminary stock, the total harmonic mass of these remaining rows must be at least
\[
 c(\log T)(\log w)^{\kappa-1}L^{-\kappa}
 \gg_{\kappa,b,d}(\log L)^{1+d(1-\kappa)}/L .
\]
Bands with active mass at most \(\kappa\) times their full mass retain every active row. All rounding together is \(O(1/w)\). Each outer band has harmonic mass \(O(1/\log w)\); dividing by that capacity yields the stated band count. A fixed-ratio version of the argument and a slightly higher carrier density give an analogous majority relative to a chosen *counting* threshold strictly below one half. This consequence quantifies a requirement on the actual set of used rows at known superlinear lengths. It supplies no upper bound of the same order for unrestricted \(Y(x)\).
