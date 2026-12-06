# Arbitrary interior changes in a repeated adjacent support

Start with the \(5m\) marks at exponents \(R+7j+i\), \(0\le j<m\), \(i\in\{0,1,3,4,5\}\), where \(R\ge7m\). Change the membership of any \(k\) distinct positions in \([R,R+7m)\). Call the resulting support \(T\). If
\[
 m\ \ge\ 3000(k+1)^2 ,
\]
then \(W_3(T)\ne W_1(S)\) for every finite ordinary support \(S\). The edited positions can occur anywhere in the interval.

If \(m\ge6000(k+1)^2\), one may also append any finite set \(H\) of exponents \(h\ge3R\) with \(\sum_{h\in H}(h+1)\le mR/2\). The same strict separation holds for \(T\cup H\). Both results allow arbitrary ordinary cardinality and apply to the registered statement whenever the required cardinalities are odd. At least one complete adjacent block survives since \(k<m\). [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)

## How a change in the input reaches the quadratic word

Put \(U=2^{7m}\), \(B=128\), \(V=B^2=2^{14}\), and \(D=693547=43\cdot127^2\). The unedited infinite periodic 2-adic mask is \(a=-59/127\). Its low \(7m\) digits are the unedited finite mask. Write the changes as \(E=\sum_{j\in J}\epsilon_j2^j\), with \(\epsilon_j=1\) for an insertion and \(-1\) for a deletion. The altered mask agrees modulo \(U\) with \(a+E\). For \(\sigma(x)=\sum_{i\in\operatorname{bits}(x)}4^i\), the quadratic coefficient \(F(x)=\sigma(3x)-6\sigma(x)-3x^2\) depends modulo \(U\) only on the low \(7m\) bits of \(x\). The infinite series converge in the 2-adic integers; all assertions about their digits can equivalently be read modulo finite powers of two. The exact baseline value is \(F(a)=-2241400/D\). [Baseline periodic calculation](https://github.com/tharunekam/math-work/blob/945ff4b5a8013a4dce04b69d538a4a60f7098368/research/math-fleet/workers/w403/adjacent-moments/universal-binary-prefix/MixedPeriodicSupports.md)

At most \(5k\) bits change between \(3a\) and \(3(a+E)\). In the binary addition of the input to its left shift, an edit at \(j\) changes the raw two-bit column sums only at \(j\) and \(j+1\). In the original periodic word there are never three consecutive raw sums equal to one: it has runs of lengths two and three separated by single zeros. A raw zero or two fixes the outgoing carry irrespective of the incoming carry. Thus a position \(i\) outside all intervals \([j,j+4]\) has its original raw sum and incoming carry. If \(i<3\), use the original zero incoming carry at the left edge whenever no earlier edit occurred.

Expanding \(F(a+E)\) gives \(F(a)\) plus a list of terms \(c2^r\). The change to \(\sigma(3a)\) contributes at most \(5k\) terms of coefficient \(\pm1\), and \(-6\sigma(a)\) contributes \(k\) of coefficient \(\pm6\). The cross term \(-6aE\) contributes \(k\) with coefficient \(\pm354/127\). The diagonal and off-diagonal terms of \(-3E^2\) contribute at most \(k(k+1)/2\), with coefficients of absolute value three or six. Consequently
\[
 N=(k^2+15k)/2 \tag{1}
\]
bounds the number of terms. This bound counts multiplicity, including terms at identical bit positions.

## Recovering stationary digit cycles between changes

Process the quadratic word in base \(V=2^{14}\) with fixed numerator denominator \(D\). The initial signed numerator is \(s=-2241400\). A term \(c2^r\) adds the integer \(\eta=cD\,2^{r\bmod14}\) at base-\(V\) position \(\lfloor r/14\rfloor\). Each \(\eta\) is divisible by 127 and \(|\eta|<V^3\). At a position first add all its increments to \(s\), obtaining \(v\); the digit is \(d=(v/D)\bmod V\) and the next numerator is \((v-Dd)/V\). This is ordinary modular reading of the exact fraction with delayed terms. Numerators stay nonzero modulo 127 since \(V\equiv1\bmod127\) and \(127\nmid2241400\).

Call an update stationary if \(-D<v<0\), and clean if there are no increments at this position. The endpoints \(0,-D\) cannot occur. To bound all nonstationary updates, use \(\rho(s)=\max(s,-D-s,0)\), the distance to the closed interval, and \(L(t)=\lceil\log_V(t+1)\rceil\) for nonnegative integers \(t\). Because \(0\le d<V\),
\[
 \rho((v-Dd)/V)\ \le\ \lfloor\rho(v)/V\rfloor .
\]
For \(v>0\), the new state is above \(-D\) and is at most \(v/V\); for \(v<-D\) the corresponding lower estimate is \(-D-\rho(v)/V\). The stationary interval is invariant on clean updates. Any update with \(\rho(v)>0\) lowers the potential \(L(\rho(v))\) by at least one. An increment raises the potential by at most \(L(|\eta|)\), since \(\rho(s+\eta)\le\rho(s)+|\eta|\) and \(u+v+1\le(u+1)(v+1)\). The initial potential is at most two and each term costs at most three. There are therefore at most \(2+3N\) nonstationary updates in any prefix.

In a clean stationary sequence, the phase \(\phi=-s/D\) lies in \((0,1)\). One step replaces the numerator modulo \(D\) by \(V^{-1}s\). Since \(D\mid(V-1)^2\), it follows that \(V^{-j}\equiv1-j(V-1)\bmod D\). The denominator of \(s(V-1)/D\) in lowest terms is 127: \(V-1=3\cdot43\cdot127\) and \(127\nmid s\). Thus every 127 successive phases form a complete coset of 127 equally spaced fractions. Its image under any power of two is again equally spaced. In each of the fourteen bit positions of the emitted digit \(\lfloor V\phi'\rfloor\), at least 63 of these phases contribute one. Every 127 clean stationary positions therefore contribute at least 882 ones, even when earlier changes altered the phase. [Exact stationary coset count](https://github.com/tharunekam/math-work/blob/55230a657607e1b340359f15da854b89c5b32012/research/math-fleet/workers/w403/adjacent-moments/universal-binary-prefix/MixedPeriodCensus.md)

Look at the first \(\lfloor m/2\rfloor\) base-\(V\) positions, all inside the first \(7m\) bits. At most \(N\) positions contain increments. Their removal leaves at most \(N+1\) clean segments. In each segment the stationary updates form a suffix, so at most another 126 positions per segment are left outside complete cycles. Including the nonstationary updates already counted, at most \(130N+128\) positions are lost. Writing \(z=\operatorname{pc}(F(a+E)\bmod U)\), and using \(882/127>6\), we obtain
\[
 z\ \ge\ 3m-780N-771 . \tag{2}
\]
When the intermediate lower bound on the number of positions is negative, (2) follows from \(z\ge0\).

## Comparison with the exceptional moment

Let \(A'\) be the finite, edited mask below \(U\). Since \(A'<U\le2^R\), the earlier quadratic decoder forces all positions of \(F(A')\bmod U\) at exponents starting at \(2R\). The possible initial part of \(3A'\) in this range is \(0,1\) or \(2\), and \(F(A')\) is divisible by four, so those bits are distinct. The ordinary linear word below \(R+7m\) retains all but at most \(5k\) of the original \(3m\) marks. Its two original block digit values are 49 and 50, each with three occupied positions. Thus a forced subset \(P\) has size at least \(3m-5k+z\). [Quadratic prefix theorem](https://github.com/tharunekam/math-work/blob/da6f411b31bf5169aaf77989af7422f4cfb3d3ed/research/math-fleet/workers/w403/adjacent-moments/universal-binary-prefix/FourBlockPrefix.md)

Put \(j_0=7(m-1)/2\). Before edits the sum of the unshifted linear positions is at least \(3mj_0\), and the core input sum is at most \(5mj_0+6(5m)\). Losing at most \(5k\) linear exponents costs at most \(10kR\), as each is below \(R+7m\le2R\). Adding up to \(k\) exceptional exponents costs at most \(2kR\). Each of the \(z\) quadratic marks is at least \(2R\). Consequently
\[
 \sum P-\sum T
 \ge (2z-2m-12k)R-2m j_0-30m
 \ge (2z-3m-12k-5)R . \tag{3}
\]

We have \(3000(k+1)^2\ge780N+6k+774\) by (1). At the threshold in the first assertion, (2) gives \(z\ge2m+6k+3\), so \(|P|\ge5m+k\ge|T|\). By (3) the exponent gain is at least \((m+1)R\ge |T|\). Since \(|T|\ge5\), the single ordinary term on \(P\) exceeds the entire exceptional moment by the factorial leading bound. This comparison uses only the minimum exponent \(R\); it also holds if edits remove that particular minimum.

At the larger threshold, (2) gives \(z\ge5m/2\). Then \(|P|-|T|\ge m/2-6k\ge m/3\), and (3) gives \(\sum P-\sum T\ge mR\). Adding exceptional marks \(h\ge3R\) cannot change the moment modulo \(2^{2R+7m}\), so \(P\) remains forced. The remote tail has at most \(m/6\) marks, and its insertion leaves an exponent gain at least \(mR/2+|H|\ge |T|+|H|\). The same factorial comparison applies to \(T\cup H\). [Moment leading bound](https://github.com/tharunekam/math-work/blob/db762ecdf9c2fe0819f2ff222b0ad4120cb874b5/research/math-fleet/workers/w403/adjacent-moments/leading-term/LeadingMoment.md)

Run `node verify_periodic_interior_edits.js` to reproduce the receipt. It checks the signed rational expansion against 480 direct finite-mask computations and replays the numerator potential and clean-cycle accounting on five larger cases, including endpoint changes and \(m=150{,}000\). These computations supplement the proof for arbitrary placements. The full registered H1 remains open.
