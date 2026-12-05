# Conditional lower prime counts in the presence of a higher marked prime

Let \(Y=\sum_p B_p w(p)\), where the independent marks have mean \(1/p\) and \(w(p)=\log(p/(p-1))\). Assume the CDF of \(Y\) has a finite positive derivative \(L\) at \(y\). Put \(H=1/h\), \(E_h=\{Y\in y+hI\}\) for a fixed bounded interval of positive length, and \(\alpha=30/43\). Let \(N_A,N_B\) count marked primes with \(\log p/\log H\) in \(A=[a_0,a_1]\), \(B=[b_0,b_1]\), respectively. Assume
\[
 0<a_0<a_1<b_0<b_1<1,\qquad b_0>\alpha,\quad a_0>\alpha b_1 .
\]
Given \(E_h\) and \(N_B>0\), the vector \((N_A,N_B)\) tends to independent Poisson variables of means \(\lambda_A=\log(a_1/a_0)\), \(\lambda_B=\log(b_1/b_0)\), with the second conditioned to be positive. This detects prime exponents arbitrarily close to \(\alpha^2\) from above, including a band below \(1/2\).

## Two-prime smoothing

Write \(o_p=1/(p-1)\), \(Q(u)=(1-e^{-u})^{-1}\), and \(k(u)=Q(u)/\log Q(u)\). Keep \(H^{a_0}\le U\le V\le H^{a_1}\), and fix \(0\le S\le C/V\). For fixed positive integers \(c,d\) and \(\mu=\operatorname{Law}(Y)\), uniformly in \(U,V,S\),
\[
 \sum_{\substack{U\le p\le V\\ H^{b_0}\le q\le H^{b_1}}}
 o_p o_q\,\mu(y+hI-S-cw(p)-dw(q))
 =
 Lh|I|\,\lambda_B\log\frac{\log V}{\log U}+o(h). \tag{1}
\]
The error is absolute, also when \(V/U\to1\).

For residual \(u=y-S-Y\), put \(z=u-cw(p)\) and \(z_{\min}=dw(H^{b_1}), z_{\max}=dw(H^{b_0})\). Away from the \(B\) endpoints the sum of \(q\)-odds contributing at fixed \(p,u\) is \((1+o(1))h|I|k(z/d)/d\). The inverse-prime interval has length \(\asymp h q^2\), exceeding \(q^{17/30+\delta}\) by the strict assumption on \(b_0\). The upper bound with this kernel and \(z_{\min}/2\le z\le 2z_{\max}\), and the lower bound with \(2z_{\min}\le z\le z_{\max}/2\), handle clipped intervals. These dilations change the kernel integral by \(O(1/\log H)\).

Away from the two \(A\) endpoints all the corresponding \(p\)'s are permitted. Split the \(z\)-range into cells with fixed ratio \(1+\xi\). For a complete cell of length \(\asymp_\xi z\), the \(p\)-odds sum is \((1+o(1))k(u/c)|\mathrm{cell}|/c\), since \(z=o(u)\) uniformly by \(a_1<b_0\). Indeed its inverse interval has length \(\asymp_{\xi,c,d} p^2 z\gg p^{17/30+\delta'}\) by \(a_0>\alpha b_1\). The short-interval PNT is uniform for both inversions; intervals longer than the stated \(p^{0.99}\) upper endpoint of Guth–Maynard Corollary 1.3 may be tiled by length comparable to \(p^{0.98}\). Bound an incomplete end cell by one whole adjacent cell. Weighting the \(p\)-sum by \(k(z/d)/d\) changes it by at most a multiplicative \(1+O(\xi)+o(1)\) within a cell. The resulting Riemann sum approximates
\[
 \int_{z_{\min}}^{z_{\max}}k(z/d)\,dz/d
 =\lambda_B+o(1).
\]
Endpoint cells cost \(O_\xi(1/\log H)\). Letting \(\xi\) decrease proves that the pair kernel at an interior residual is \((\lambda_B+o(1))h|I|k(u/c)/c\); everywhere in its support it is \(O(h k(u/c))\). [Guth and Maynard](https://doi.org/10.4007/annals.2026.203.2.6)

The exceptional strips at \(u=cw(U),cw(V)\) have width \(O(z_{\max}+h)=o(1/V)\). At an endpoint with \(p\)-scale \(W=U\) or \(V\), their \(\mu\)-mass after translation is \(O(1/W)\), while their kernel is \(O(hW/\log W)\). Their total contribution is \(O(h/\log H)\), including overlapping strips. The full cumulative law satisfies \(\mu([y-S-u,y-S])=Lu+o(u)\) uniformly whenever \(u\ge c'/V\) and \(u\ll1/U\), since \(S=O(u)\). Stieltjes integration against the decreasing \(k(u/c)/c\) therefore costs \(o(1)\) relative to unit absolute scale: endpoint products are \(O(1/\log H)\) and the kernel integral is bounded. Its integral over \(cw(V)\le u\le cw(U)\) equals \(\log(\log V/\log U)+o(1)\). This proves (1).

## Factorial moments and conditioning

For integers \(r\ge1,\ s\ge1\), expand \((N_A)_r(N_B)_s\) on \(E_h\). Independent deletion gives the product of the selected odds times the probability of the displaced hit with those bits zero. Initially allow those bits to be free. Order the \(A\)-tuple to distinguish its smallest prime \(p\), and distinguish one \(B\)-prime \(q\). For fixed remaining primes, the upper bound for \(p\) is the smallest of the other \(A\)-primes or \(H^{a_1}\). All remaining shifts sum to \(O_{r,s}(1/V)\). Thus (1) integrates the two distinguished variables and replaces their contribution by \(Lh|I|\) times the corresponding ordinary prime-odds sums, with uniform \(o(h)\) error. The total odds of every remaining tuple are bounded. Open or closed prime cutoff conventions make a uniform \(o(1)\) difference to the ordinary odds. If necessary apply the computation first with weak ordering and freely repeated indices: collision classes have a vanishing extra factor as follows.

A collision of two indices in one band leaves at least one distinct prime in each band, with a positive integer coefficient at that prime. The same kernel estimate (1) with those coefficients, and the bound on the weighted sum of remaining shifts, gives an \(O(h)\) tuple bound. The additional odds factor of any repeated index is \(O(H^{-a_0})\). There are finitely many collision patterns. Restoring the deleted zero-bit conditions costs \(o(h)\) in the same way: a reselected prime supplies another odds factor and doubles its shift. The estimates also hold when the coefficient on a remaining fixed prime increases. Mertens' theorem now gives
\[
 \mathbb E[(N_A)_r(N_B)_s\mid E_h]\longrightarrow \lambda_A^r\lambda_B^s
 \qquad(r\ge0,\ s\ge1).
\]
For \(r=0\) this is the ordinary one-band conditional Poisson theorem above \(\alpha\), or the single-prime version of (1).

Weight the conditional probability by \(N_B/\mathbb E[N_B\mid E_h]\). The displayed limits determine all joint factorial moments in this new probability, using \(n(n)_j=(n)_{j+1}+j(n)_j\). They are the factorial moments of independent \(\operatorname{Pois}(\lambda_A)\) and \(1+\operatorname{Pois}(\lambda_B)\); those laws are moment determinate. Dividing by \(N_B\) on its positive support recovers the asserted law conditioned on presence.

This argument supplies no distribution of \(N_A\) on the event \(N_B=0\). At nonattained rational centres a near hit forces denominator \(\gg H\). Even a single mark from each of two successive minimal exponent ranges can already clear that condition, since \(\alpha+\alpha^2>1\). The marked theorem accordingly remains consistent with a finite positive derivative.
