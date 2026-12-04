# First positive real numerator zero for every saturated rectangular board

Let \(3\le k<m\) be integers. Normalize the spectral variable to \(u=z/m\) for an \(m\)-by-\(k\) board, and normalize the cleared matching-recurrence numerator \(P\) by \(P(0)=1\). Its first positive real zero \(r_{m,k}\) satisfies
\[
\boxed{\quad 1+\frac{m-k}{m(k-1)}<r_{m,k}
<1+\frac{m-k+1}{m(k-2)}.\quad} \tag{1}
\]
The enclosure has width \(u_2-u_1=(m-1)/[m(k-1)(k-2)]\), so it locates the zero to *uniform additive error less than* \(1/[(k-1)(k-2)]\) at every board height, including arbitrarily large \(m\). In particular the estimate is uniform in the aspect ratio.

The equality case \(m=k\) has its separate [square proof](../SQUARE_FIRST_ZERO.md). The theorem concerns the rational continuation, not convergence of the original exponential integral to the right of its first pole. It locates the first **real** zero and does not bound nonreal zeros by itself. For every fixed surplus \(m-k\ge1\), \(r_{m,k}-1=\Theta(k^{-2})\). If \(k\to\infty\) and \(m-k\to\infty\), the two bounds squeeze to
\[
r_{m,k}-1\sim\frac{m-k}{mk}.
\]
In particular if \(m/k\to\gamma>1\), then \(k(r_{m,k}-1)\to1-1/\gamma\). Reflection gives the same conclusions for a \(k\)-by-\(m\) board.

Put \(a=m-k\), \(q=k-2\), and let \(u_1,u_2\) denote the two endpoints of (1). The surplus-one case has a double pole at \(u_2\), settled with both explicit leading coefficients in [FIRST_TWO_POLES.md](FIRST_TWO_POLES.md). Below assume \(a>1\); for integer dimensions this means \(a\ge2\).

The same enclosures hold for the **algebraically continued recurrence** at every real height \(m\ge k+1\). For fixed integer \(k\), both the original triangular transform and the finite residual-chain transform are rational functions of \((m,u)\); the binomial coefficients in the latter are at fixed integer particle counts. Their stripped identity holds at infinitely many integer heights, hence holds identically after clearing denominators. For \(m>k+1\), all transition weights remain nonnegative and the strict ordering \(2a>a+1\) used below still holds; the endpoint \(m=k+1\) is the independently proved double-pole case. Probability statements about physical boards use integer dimensions.

## Divisors and the first pole

Use the [saturated residual recurrence](../saturated-residual-chain.md) and the same notation as in the surplus-one argument. Strip the independent Gamma factor: the residual transform is \(R_{k,0}(u)=(1-u)^k F(mu)\). Write
\[
D_{s,t}=s+t-u\,mt/(m-s).
\]
At a positive pending count \(t=k-s-b\), the state's pole is \(1+s(a+b)/[m(k-s-b)]\). The smallest is \(u_1\) at \((s,b)=(1,0)\), and the next is \(u_2\) at \((1,1)\), both unique. Indeed \(s\ge2\) gives numerator \(s(a+b)\ge2a>a+1\) and denominator at most \(m(k-2)\); with \(s=1\) the remaining candidates strictly increase with \(b\).

Before \(u_1\) all residual denominators are positive, and \(R_{k,0}\) is finite and positive there, including at \(u=1\). The path reaching \((s,t)=(1,k-1)\) has positive weight before the pole, and no other state shares that denominator. The exact normalized leading term is
\[
\lim_{u\to u_1}(1-u/u_1)R_{k,0}(u)
 =\left(\frac{k-1}{ma}\right)^{k-1}\prod_{s=2}^k(m-s)>0. \tag{2}
\]
To see this, the full-count path must retain every pending particle and create one new particle at each original departure, with no pending deaths. Its stage-\(s\) factor is \(A_s=\frac{s(s-1)}{mD_{s,k-s}}((s-1)/s)^{k-s}\). At \(u_1\), \(D_{s,k-s}=k(s-1)a/[(k-1)(m-s)]\). The power product over \(s=2,\ldots,k\) is \(1/(k-1)!\). The last-row factor is \(k^{k-2}\) by the row computation (3) in FIRST_TWO_POLES. Substitution gives (2).

## Why the second normalized leading coefficient is positive

All quantities in this section are evaluated at \(u_2\) unless otherwise indicated. The one-count deficit that singles out the second pole permits an exact two-path calculation. On first arriving at row \(s=1\), only pending counts \(q\) and \(q+1\) can feed the pole at \(q\). The simple leading coefficient of \(R_{1,q}\) is \((q+1)^{q-1}\). That of \(R_{1,q+1}\), in the same units, is \(-q(q+1)\) because \(D_{1,q+1}(u_2)=-1/q\). All smaller pending counts are regular there. It is essential to account for the negative contribution.

At row \(s\ge2\) set \(T=k-s\). A transition from \((s,T)\) to \((s-1,T+1)\) with no deficit has transfer factor \(A_s\) as above. After precisely one deficit, the analogous transfer from \((s,T-1)\) to \((s-1,T)\) has ratio to \(A_s\)
\[
g_s=\frac{s}{s-1}\frac{D_{s,T}}{D_{s,T-1}}.
\]
A single deficit first incurred at row \(s\), followed by departure to the next row, has transfer relative to \(A_s\)
\[
 h_s=\frac{m-s+1+T}{s-1}+\frac{Ts}{(s-1)D_{s,T-1}}. \tag{3}
\]
There are exactly three possibilities: retain all pending particles and skip the birth; lose one in the thinning at the original departure and add a new particle; or a pending particle dies before the original departure, which then retains all remaining pending particles and adds a new one. They contribute respectively \((m-s+1)/(s-1)\), \(T/(s-1)\), and the final term in (3). The missing-count deficit can never decrease. Thus every path reaching row one with a single deficit has exactly one such stage, and none of its other stage transitions create a deficit. At \(s=k,T=0\) only the skipped birth can occur; factors involving a fictitious \(T-1\) are multiplied by zero there.

Let \(W=\prod_{s=2}^k A_s>0\). This is the transfer of the sole maximal path to row one. The transfer of all paths arriving there one below maximum, divided by \(W\), is
\[
S=\sum_{s=2}^k h_s\prod_{j=2}^{s-1}g_j.
\]
All \(g_j\) which occur are positive since \(a>1\). To control the subtraction of \(q(q+1)\), set \(f_s=(k-s)(k-s-1)/s\). Direct algebra gives the key identity
\[
h_s+g_sf_s-f_{s-1}=\frac{m-s+1}{s-1}>0. \tag{4}
\]
One direct verification substitutes
\[
D_{s,T}=\frac{[1+a(k-1)]s-k(a+1)}{(k-2)(m-s)},\qquad
D_{s,T-1}=\frac{(k-1)(s-1)(a+1)}{(k-2)(m-s)} .
\]
The cancellation is stronger: it works for every spectral parameter for which these stage denominators are nonzero. In the formulas before evaluating at the pole, the numerator of the remainder in (4) after subtracting the right-hand side is proportional to
\(T[s+(T-1)D_{s,T}-TD_{s,T-1}]\), which vanishes identically because \(D_{s,t}=s+c_st\). This observation and the limit from two simple poles to the surplus-one double pole are detailed in the [independent review](SATURATED_POLE_REVIEW.md). Here and throughout, a positive normalized leading coefficient \(C=\lim(1-u/u_j)R(u)\) at a simple pole is distinct from the coefficient of \((u-u_j)^{-1}\), which is \(-u_j C\).

Multiplying (4) by the prefix product and telescoping, using \(f_1=q(q+1)\), \(f_k=0\), proves
\[
 S-q(q+1)=\sum_{s=2}^k\frac{m-s+1}{s-1}\prod_{j=2}^{s-1}g_j>0. \tag{5}
\]
Consequently the **actual** second normalized Laurent coefficient is
\[
\lim_{u\to u_2}(1-u/u_2)R_{k,0}(u)
 =W(q+1)^{q-1}\sum_{s=2}^k\frac{m-s+1}{s-1}\prod_{j=2}^{s-1}g_j>0. \tag{6}
\]
This proof uses only the finite first-event recursion. The leading terms are simple because there is one critical state and the process is acyclic. The right-hand limit at \(u_1\) is \(-\infty\); the left-hand limit at \(u_2\) is \(+\infty\). There is no pole between them, and the real residual was positive before the first one. Restoring \((1-u)^{-k}\) does not introduce a numerator zero at \(u=1\), and neither (genuine) residual pole is a zero of the cleared numerator. Thus the first positive real numerator zero exists and lies strictly between the two poles, proving (1).

The [independent exact checker](check_saturated_poles.py) verifies the rational identity (4) symbolically, reconstructs the original recurrence numerator without the residual model, and evaluates both Laurent coefficients by dividing by the remaining nonvanishing spectral factors. [Its receipts](SATURATED_POLES_CHECK.json) give explicit examples, separate from the all-parameter proof above.
