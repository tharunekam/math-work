# Stationary populations at every fixed terminal gap

For each fixed even gap \(g\ge20\) and \(\epsilon>0\), the number of lower terminal orders \(K\le Y\) at which a positive registered affine collision can have either stationary population at most \(K^{1-\epsilon}\) is
\[
                      o(\log\log Y)\qquad(Y\to\infty).
\]
This holds for both orientations, every positive speed and every mark height. The lower orders are themselves powers of two. For \(g=2\) the corresponding exceptional set of orders is finite by [GapTwoStationaryGrowth.md](GapTwoStationaryGrowth.md). For every fixed \(M\), the count of possible orders with the two stationary populations differing by at most \(M\) is \(o(\log\log Y)\) **even when the gap varies freely**. The conclusions are restrictions on positive affine families in @kamijyojapan's registered adjacent-support question. Its isolated collisions and unrestricted cases remain open.

## Excluding all rational leading phases

We use the proved expansion and notation of [FixedGapOrderSpacing.md](FixedGapOrderSpacing.md). Fix one orientation and stationary difference \(r=t-v\), with \(r\ge g+2\). For an unstable gap there is already at most one possible lower order. Otherwise write
\[
 d=r+a-b,\quad \sigma=g+a-b-1,\quad \ell=d-\sigma-1,\quad
 H=\nu_2((g-1)!)+a-1,\quad m=v+b+(d+1)/2,
\]
where \(\{a,b\}=\{0,2\}\), with \(a\) on the smaller terminal. Here \(m\) is half-integral, \(d\) is even, \(\sigma\ge17\) is odd and \(0<H<\sigma\). Fix \(q=A\bmod d\), \(K=2^A\), and let \(X=2^{(A-q)/d}\). The expansion is
\[
 m=K u(z)-U/d+O_{g,d}(m^{-1}+m/K),\qquad
 z=2^{H/d}K^{-\sigma/d},\qquad
 u(z)=\sum_{j\ge1}c_jz^j,\qquad
 c_j={1\over j}{j\ell/d\choose j-1}.
\]
The real constant \(U\) is the difference of the reciprocal sums of the two fixed limiting stationary masks. In particular \(|U|<1\), and \(m\asymp X^{d-\sigma}\). Set \(J=\lfloor d/\sigma\rfloor\) and let \(P_q(X)=K\sum_{1\le j\le J} c_j z^j\).

If \(d\nmid H-\sigma q\), the leading coefficient is irrational. The spacing theorem already shows that there are only \(o(\log\log Y)\) possible orders in this residue up to \(Y\). Indeed it shows the ratios of consecutive allowed \(A\)'s in this residue tend to infinity if the list is infinite.

Suppose now that \(d\mid H-\sigma q\). Every coefficient in \(P_q\) is rational. There is no constant term: \(\sigma\mid d\) would force \(\sigma\mid H\). The preceding article already excludes an infinite sequence in this residue when \(d\le 3\sigma\), by half-integrality and the odd denominators of \(c_1,c_2\). We give an argument for every \(d>2\sigma\).

Let
\[
     \delta=(J+1)\sigma-d .
\]
Since \(\sigma\nmid d\), we have \(0<\delta<\sigma\). The coefficient \(c_{J+1}\) is nonzero. Indeed \(j=J+1\) satisfies \(j\sigma>d\), while
\[
   {j(\sigma+1)\over d}\le {\sigma+1\over \sigma}
                  +{\sigma+1\over d}<2
\]
using \(d>2\sigma\) and \(\sigma\ge17\). Consequently the upper binomial parameter \(j\ell/d=j-j(\sigma+1)/d\) lies strictly between \(j-2\) and \(j-1\); every factor in this binomial coefficient is nonzero.

Here \(m^{-1}+m/K=O(X^{-\sigma})\). The first omitted term in the convergent series, of strictly larger order than that error, gives a nonzero real constant \(B\) with
\[
           m-P_q(X)=-U/d+B X^{-\delta}+O(X^{-\sigma}).
\]
The subsequent series terms are \(O(X^{-\delta-\sigma})\). On powers of two all values of the fixed rational polynomial have a common bounded denominator. Thus \(m-P_q(X)\) takes values in a fixed discrete subset of \(\mathbb R\). Along an infinite sequence of allowed orders its convergence to \(-U/d\) forces exact equality there for every sufficiently large order. The displayed nonzero correction contradicts this. This argument uses only that \(U\) is fixed, with no arithmetic assumption on it.

We have proved that **every rational leading phase is finite**, for all fixed \(g,r\). A further necessary condition for any remaining infinite sequence is that \(U\) is transcendental. If \(U\) were algebraic, \(2m\) would approximate the algebraic-coefficient polynomial \(2P_q(X)-2U/d\) to a negative power of \(X\). The power-sum consequence of the \(2\)-adic Subspace Theorem in [the gap-two proof](GapTwoStationaryGrowth.md) forces that polynomial to be rational on an infinite sequence. That contradicts the irrational leading coefficient in every remaining phase. We do not assert that the limiting masses are algebraic.

## Removing the difference and orientation restrictions

There are finitely many residues at fixed \(r,g\). Hence \(o(\log\log Y)\) possible orders occur at that fixed difference, including both orientations. The earlier [factorial comparison](StationaryCountOrdering.md) gives
\[
 K^{r-g+1}<2e^2 N^{r+a-b},\qquad N=\max(2,t+a,v+b).
\]
The two stationary populations bound one another by twice the other plus an absolute constant. If either is at most \(K^{1-\epsilon}\), then for all sufficiently large \(K\) and \(0<\epsilon<1\) we have \(N\le K^{1-\epsilon/2}\). Taking logarithms gives a bound for \(r\) depending only on \(g,\epsilon\). The finite union over these differences proves the first theorem. For \(\epsilon\ge1\) use any smaller positive \(\epsilon<1\).

Finally, a bounded absolute stationary difference forces the fixed gap into a finite list because \(r\ge g+2\) whenever \(g\ge20\), and the prior [terminal-gap theorem](AdmissibleTerminalGaps.md) allows only \(g=2\) or even \(g\ge20\). At gap two every bounded difference permits only finitely many lower orders. This proves the all-gap conclusion.

## Spacing even when the count difference changes

Fix \(g\), the orientation and a bound on \(r=t-v\). If the resulting set of distinct allowed orders is infinite then, for every fixed \(C>1\), its successive members eventually satisfy \(K_{\rm next}>K^C\). This strengthens the count result even when consecutive orders have different stationary differences or different residues. It also applies to the orders with either population \(\le K^{1-\epsilon}\), since they have bounded \(r\).

Otherwise there are infinitely many pairs \(A<A'\le CA\). Keep their two \(d,d'\) and their two residues fixed along a subsequence. At both ends the phases must have irrational leading coefficient, because every rational phase has only finitely many orders. Compare the integer \(Z=d'm'-dm\). The two expansions for the respective sizes contain the same constant \(-U\) after scaling by \(d,d'\), because the gap and orientation are fixed. Thus \(Z\) is an algebraic linear combination of integer powers of 2 to error \(O(2^{-\eta_0 A})\) for some fixed \(\eta_0>0\). The degrees and coefficients in each of the two finite polynomials are fixed. Group positive powers at constant exponent differences along a subsequence as in [the earlier spacing lemma](FixedGapOrderSpacing.md). Keeping 1 as a separate coordinate, the same small linear form at infinity and the coordinate forms at 2 yield an exact rational linear dependence along an infinite subsequence. The growing representatives, taken in decreasing magnitude, have successive ratios tending to infinity. This forces the coefficient of \(Z\) in that dependence to be nonzero. Comparing the resulting *exact rational expression* for \(Z\) with its algebraic approximation, then dividing out each successively largest power, shows each grouped coefficient is rational, including the constant.

The top group must include both leading terms: otherwise it is just one irrational leading coefficient. Put \(D=\operatorname{lcm}(d,d')\). Each of the two positive leading amplitudes is \(d_i\) times a power of \(2^{1/D}\); both have nonintegral exponents when expressed as powers of 2, even after the integer shifts within the group. Eisenstein's criterion for \(x^D-2\) shows that the powers \(2^{j/D}\), \(0\le j<D\), are independent over \(\mathbb Q\). Therefore the difference of those two amplitudes can be rational only if their fractional exponents agree and the amplitudes cancel exactly. It follows that \(d'/d\) is a power of 2. If \(d=d'\), equality of the top terms gives
\(d\,2^{H/d}K^{1-\sigma/d}=d\,2^{H/d}(K')^{1-\sigma/d}\), contrary to \(K<K'\).

Suppose \(d\ne d'\). Every constant term in the truncated polynomials is a rational multiple of \(2^{H/\sigma}\): it occurs only at \(j=d_i/\sigma\). Since \(0<H<\sigma\), this radical is irrational. The constant coefficient of the exact expression for \(Z\), already shown rational, must therefore be zero. All other terms are fixed rational multiples of growing integer powers of 2, so their sum has 2-adic valuation tending to infinity, allowing valuation infinity for a zero. But half-integrality gives
\(\nu_2(dm)=\nu_2(d)-1\) and \(\nu_2(d'm')=\nu_2(d')-1\). These are distinct because \(d'/d\) is a nontrivial power of 2. Hence \(\nu_2(Z)\) equals their fixed minimum. This proves the claimed separation. The counting result for different orientations or different gaps uses a finite union; their limiting reciprocal differences need not agree.

## Independent arithmetic check on differences through 1,024

The preceding proof has no numerical ceiling. The two integer implementations of the separate limiting-mass test also verify its prediction across \(20\le g\le1022\), all stationary differences through 1,024, both orientations and 1,024 bits of each limiting mask. Invoke either previous verifier with the option `--uniform`. Every finite certificate tests a closed interval. The complete row digest, including failed phases, is in [the replay record](all-gap-spacing-check.json).

[Python moment recurrence](verify-fixed-gap-spacing.py) · [Independent JavaScript elementary-symmetric coefficients](verify-fixed-gap-spacing.cjs)
