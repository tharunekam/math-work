# Collisions between Fibonacci–Catalan shifts

Write \(F_2=1,F_3=2,\ldots\) and \(C_1=1,C_2=2,\ldots\) with the registered index conventions. For \(X\ge3\), let \(E(X)\) count unordered pairs of different index pairs satisfying \(F_s+C_j=F_r+C_t\le X\). Then
\[
 E(X)\ll (\log(2X))^{2/3}.
\]
Consequently, for all but \(O(X/(\log X)^{1/3})\) integers \(n\le X\), every Hou–Zeng representation of \(n\) uses a different odd prime. If \(D(n)\) counts distinct odd prime summands, then
\[
 0\le \frac1X\sum_{n\le X}\bigl(a(n)-D(n)\bigr)
 \ll (\log X)^{-1/3}.
\]
The same error estimate, with a constant depending on the modulus, holds for averages over any fixed arithmetic progression and its dyadic windows. In particular the distinct-prime mean inherits both divergent terms of any two-term indexed mean with bounded error. This is a written mathematical argument. It gives no positivity assertion for an individual \(n\).

## Lattice points near a sequence with small positive curvature

Let \(T=\log(2X)\), suppose \(V\ll T\), and work on an integer interval in \([V,2V]\). For a real sequence \(f\) with \(c/V^2\le\Delta^2 f\le C/V^2\), the number of integers \(v\) there for which \(f(v)\) is within \(A/T^2\) of an integer is \(O_{c,C,A}(1+V^{1/3})\). Adding any real constant to \(f\) leaves this bound uniform.

Take blocks of length \(\max(1,\lfloor\eta V^{2/3}\rfloor)\), choosing the fixed \(\eta>0\) sufficiently small. On a block of length \(H\), the deviation of \(f\) from a secant line is \(O(CH^2/V^2)\) by summing first differences. For any three indicated lattice points the absolute doubled triangle area is therefore \(O(CH^3/V^2+AH/T^2)\). For large enough \(V\) this is strictly below 1. The determinant is an integer, so all indicated points in that block lie on one line. Bounded \(V\) is immediate.

Subtract that line to obtain a sequence \(g\). On the integer axis, the strip \(-A/T^2\le g\le A/T^2\) is the union of at most two intervals by convexity. Within each such interval of length \(H'\), the lower second-difference bound forces the difference of the endpoint average and a middle value to be \(\gg ((H'-1)^2-O(1))/V^2\). Every value in the interval lies in a strip of width \(2A/T^2\), so \(H'=O(1+V/T)=O(1)\). Each block contributes \(O(1)\) points, proving the bound. Dyadic summation through \(v\ll T\) gives \(O(T^{1/3})\) hits.

## The logarithmic sequence for a Catalan difference

Put \(\phi=(1+\sqrt5)/2\). The exact recurrence gives
\[
 \Delta^2\log C_t=\log\!\left(1+\frac{3}{(2t+1)(t+3)}\right)\asymp t^{-2},
\]
using the forward second difference. For a fixed gap \(h\ge1\), consider
\[
 R_h(x)=\prod_{k=0}^{h-1}\frac{x-k+1}{4(x-k)-2}.
\]
At integer \(t>h\), \(R_h(t)=C_{t-h}/C_t\). For \(x\ge 2h+4\), each positive factor is at most \(1/2\). The first and second derivatives of its logarithm are \(O(x^{-2})\) and \(O(x^{-3})\), as follows directly by differentiating \(\log(x-k+1)-\log(4(x-k)-2)\). Hence
\[
 |R'_h(x)|\ll 2^{-h}h/x^2,\qquad
 |R''_h(x)|\ll 2^{-h}(h/x^3+h^2/x^4).
\]
In particular \((\log(1-R_h))''=O(x^{-3})\) uniformly in \(h\). The second difference of this smooth correction has the same bound by double integration on a unit square. It follows that both
\(\log_\phi(\sqrt5 C_t)\) and
\(\log_\phi(\sqrt5(C_t-C_{t-h}))\) satisfy the lattice lemma on every dyadic interval above a sufficiently large constant and \(2h+4\). All comparison constants are absolute.

As a first consequence, the number of \((s,t)\) with both terms at most \(X\) and
\[
 |F_s-C_t|\le A\max(F_s,C_t)/T^2
\]
is \(O_A(T^{1/3})\). For \(t=O(\log T)\) comparability and exponential growth give \(O(\log T)\) pairs. At larger indices Binet's formula, with bounded absolute error, turns the displayed inequality into distance \(O_A(T^{-2})\) of \(\log_\phi(\sqrt5 C_t)\) from \(s\). Apply the lattice lemma. All indices of terms up to \(X\) are \(O(T)\).

## Counting the collisions

By strict monotonicity each collision has a unique orientation \(s>r\) and \(t>j\). It satisfies
\[
 F_s-F_r=C_t-C_j,\qquad i=s-r,\quad h=t-j.
\]
Take \(L=\lceil K\log(2T)\rceil\) with an absolute \(K\) chosen so that \(2^{-L}\) and \(\phi^{-L}\) are \(O(T^{-3})\). For \(t\le 2L+O(1)\), the inequality \(F_{s-2}\le F_s-F_r\le C_t\) forces \(s=O(\log T)\). Counting all four indices directly in that range costs \(O((\log(2T))^4)\).

For larger \(t\), Binet's formula yields uniformly in \(i\)
\[
 F_s-F_{s-i}=\phi^s(1-\phi^{-i})/\sqrt5+O(1).
\]
The error is uniformly bounded since \(s-i\ge2\). Throughout this range \(C_t-C_{t-h}\ge C_t/2\), which grows fast enough that the bounded absolute error is \(O(T^{-2})\) relative to it. Enlarge \(K\) if necessary. If \(i\le L\), keep the factor \(1-\phi^{-i}\) exactly. If \(i>L\), replace it by 1. If \(h\le L\), keep the exact Catalan difference. If \(h>L\), replace that difference by \(C_t\), since \(C_{t-h}/C_t\le2^{-h}\). For fixed values of all short offsets this gives distance \(O(T^{-2})\) from \(s\) for the appropriate logarithmic sequence above, translated by the fixed constant \(-\log_\phi(1-\phi^{-i})\) when \(i\) is short. The implied constant is uniform.

When either offset is short, there are \(O(L^2)\) choices for the fixed offsets, counting also the cases with just one short offset. For each choice the lattice lemma gives \(O(T^{1/3})\) possible larger pairs \((s,t)\). If one offset was left unspecified the exact difference equation determines the remaining index uniquely. The total here is \(O(T^{1/3}L^2)\).

When both offsets are long, the larger pair itself satisfies \(|F_s-C_t|\ll\max(F_s,C_t)/T^2\). There are \(O(T^{1/3})\) such pairs. Fix one and write \(d=F_s-C_t\). Its companion solves \(F_r-C_j=d\). If \(\max(F_r,C_j)\le (1+|d|)T^2\), the larger term is between \(\max(1,|d|)\) and \((1+|d|)T^2\). This multiplicative interval contains \(O(\log(2T))\) terms from each sequence, since their successive ratios are bounded below by a constant greater than one. Each determines its companion exactly. In the complementary range the companion is another near pair, giving \(O(T^{1/3})\) possibilities. This includes \(d=0\). Both-long collisions therefore contribute \(O(T^{2/3}+T^{1/3}\log(2T))\). This dominates the short-offset and initial bounds asymptotically.

Finally, every colliding shift at one integer \(n\) is added to an odd prime no larger than \(X\). A shift of multiplicity \(m\) contributes \(m-1\le\binom m2\) to the excess of indexed over distinct-prime witnesses at such an \(n\). Summing over \(n\le X\) gives at most \(\pi(X)E(X)\ll X/T^{1/3}\). This proves both claims about registered representations.
