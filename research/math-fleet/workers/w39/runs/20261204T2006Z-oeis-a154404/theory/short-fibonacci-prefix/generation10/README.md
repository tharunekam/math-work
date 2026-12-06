# Short Fibonacci prefixes: a uniform two-prime estimate and two scales

Scope: written, unconditional consequences for the **registered** indices \(s\ge2,\ t\ge1\), odd prime \(p\), \(n=p+F_s+C_t\). This does not prove the original assertion for every \(n>4\), and it does not claim a counterexample. The analytic argument is not Lean-formalized. The existing sharp global two-fold shift bound is kernel verified; the remaining analytic inputs are classical results and the elementary deductions below. No novelty claim beyond the present worker's earlier notes.

Put \(L=\log X,\ u=\log L\) for sufficiently large \(X\); all unspecified constants below are absolute, except those explicitly depending on a fixed exponent or moment. Count distinct odd prime summands when counting shifts, and indexed triples only where stated.

## 1. A uniform singular-weight bound for short consecutive index blocks

For a nonzero integer \(d\) let
\[
w(d)=\prod_{\substack{q\mid d\\q>2\ {\rm prime}}}(1+1/(q-2)).
\]
Let \(I\) be any interval of \(K\ge1\) consecutive registered Fibonacci indices and let \(b\) be any integer. Assume \(|b-F_s|\le 2X\) throughout \(I\). For every fixed positive integer \(k\),
\[
\sum_{\substack{s\in I\\b-F_s\ne0}} w(b-F_s)^k \ll_k K+u^k. \tag{1}
\]
In particular the first moment costs \(O(K+u)\), even when \(K\) is much smaller than \(\log X\).

Proof. Telescope the product in the largest prime factor, with \(\beta_k(q)=(1+1/(q-2))^k-1\ll_k 1/q\). The product over all primes below \(q\) of \(1+\beta_k(\ell)\) is \(O_k((\log(2q))^k)\): for \(\ell>2\), the unpowered factor is \((1-1/\ell)^{-1}(1+1/(\ell(\ell-2)))\), and the second product converges absolutely. Mertens' product estimate therefore gives
\[
w(d)^k\le 1+C_k\sum_{q\mid d,\ q>2}\frac{(\log(2q))^k}{q}.
\]
Choose \(Z=L^2\). For any nonzero \(|d|\le 2X\), the contribution from \(q>Z\) is \(O_k(L(\log Z)^{k-1}/Z)=O_k(u^{k-1}/L)\). Indeed \((\log(2q))^k/(q\log q)\) is \(O_k((\log Z)^{k-1}/Z)\) throughout \(q>Z\) for large \(Z\), and \(\sum_{q\mid d}\log q\le\log|d|\).

Let \(P(q)\) be the least Fibonacci-pair period modulo \(q\). Cassini implies at most four occurrences of any given Fibonacci residue in a full period (see the earlier finite-prefix argument). Thus at most \(4(K/P(q)+1)\) indices in the interval hit \(b\bmod q\). The series
\[
\sum_{q>2} \frac{(\log(2q))^k}{q P(q)}
\]
converges. In a dyadic block \([Y,2Y]\), every prime with \(P(q)\le Y^{1/3}\) divides the nonzero product \(\prod_{1\le j\le \lfloor Y^{1/3}\rfloor}F_j\), whose logarithm is \(O(Y^{2/3})\). There are \(O(Y^{2/3}/\log Y)\) such primes, so their total contribution is \(O_k(Y^{-1/3}(\log Y)^{k-1})\). The other primes gain \(1/P(q)\le Y^{-1/3}\); even the trivial bound of \(2Y\) terms makes the dyadic sum convergent. Finally \(\sum_{q\le Z}(\log(2q))^k/q=O_k((\log Z)^k)\), by the standard Chebyshev bound \(\sum_{q\le y}\log q=O(y)\) and partial summation. Summing the displayed product inequality proves (1), with the omitted zero terms never assigned a prime weight. All estimates are uniform in \(b\) and the starting point of the interval.

This is a short-block version of the earlier full-length mean estimate in [EVERY-CATALAN-INDEX.md](../../prescribed-minimum/EVERY-CATALAN-INDEX.md). In contrast to that estimate, it retains an explicit additive error rather than assuming \(K\asymp L\).

## 2. A rectangular witness theorem

Take a consecutive index block \(I\) of length \(K\), and any set \(T\) of \(J\) distinct positive Catalan indices. Assume all \(F_s,C_t\) in these sets are at most \(X^\theta\), for a fixed \(0<\theta<1\). Fix target parity \(e\in\{0,1\}\). Let \(H\) be the number of distinct shifts \(h=F_s+C_t\) from this rectangle with \(h\equiv1-e\bmod2\). On the dyadic interval \(X/2\le n\le X\) let \(r(n)\) count distinct such shifts for which \(n-h\) is an odd prime. Then
\[
\sum_n r(n) \sim \frac{XH}{2L},\qquad
\sum_n r(n)^2 \ll \frac{XH}{L}\left(1+\frac{J(K+u)}L\right). \tag{2}
\]
The first relation is uniform in the rectangle when \(H>0\); empty rectangles have zero counts. Here and below the sum can be over all integers in the interval, because witnesses automatically have target parity \(e\). In particular, for \(H>0\), at least
\[
\gg \frac{XH}{L+J(K+u)}
\]
integers of that parity have \(r(n)\ge H/(2L)\).

Proof. Each distinct shift is \(O(X^\theta)\), so the prime number theorem gives \(X/(2L)(1+o(1))\) odd primes in \([X/2-h,X-h]\), uniformly in the shifts. The diagonal of the second moment is the first moment. For distinct shifts the usual uniform two-prime upper-bound sieve gives
\[
\#\{n\in[X/2,X]: n-h,n-h'\text{ odd primes}\}\ll Xw(h-h')/L^2.
\]
This is the same Montgomery–Vaughan large-sieve bound detailed in [EVERY-CATALAN-INDEX.md](../../prescribed-minimum/EVERY-CATALAN-INDEX.md) with modulus 2; small prime values cost \(O(X^{1/8})\) per pair, absorbed in the displayed bound. The bound is uniform for the differences here (and for shifts of either size up to \(X\)). For each fixed \(h\) and \(t\in T\), apply (1) with \(k=1\), \(b=h-C_t\). Sum over all indices \(s\in I\), omitting zero differences. Every distinct second shift is counted at least once in this sum; overcounting causes no problem. Thus the off-diagonal ordered-pair total is \(O(X H J(K+u)/L^2)\). This proves (2). At most \(X/2+O(1)\) integers in the whole interval contribute \(< H/(2L)\) each, so the mass on the remaining integers is \(\gg XH/L\). Cauchy–Schwarz with (2) gives the stated count. A distinct shift at fixed \(n\) gives a distinct prime.

When \(K\ge6\), the parity pattern of \(F_s\) has period 3 with one even and two odd entries. Thus each row has at least \(K/6\) eligible pairs for either target parity. The sharp two-fold multiplicity of the sum \(F_s+C_t\) (ordinary Lean run [47455448417](https://github.com/tharunekam/math-work/actions/runs/47455448417)) gives \(KJ/12\le H\le KJ\). It follows that at least
\[
\gg X\frac{KJ}{L+(K+u)J}
\]
integers of either fixed parity have \(\gg KJ/L\) distinct prime witnesses in the rectangle. In particular choose \(I=[2,K]\), with \(6\le K-1\) and \(K\le L/(4\log 2)\), and all \(1\le t\le\lfloor L/(4\log4)\rfloor\). The elementary bounds \(F_s\le2^s,\ C_t\le4^t\) ensure \(\theta=1/4\). Changing the block length \(K-1\) to \(K\) affects only absolute constants. There are \(J\asymp L\) rows, so
\[
\#\{n\in[X/2,X],\, n\equiv e\bmod2:\text{ at least }cK\text{ distinct primes with }s\le K\}
\ \gg X\frac{K}{K+u}. \tag{3}
\]
All these witnesses use \(t\le L/(4\log4)\). Hence already with \(K\asymp\log\log X\) a positive fraction of each parity has \(\gg\log\log X\) distinct prime summands using that very short Fibonacci prefix. This complements the previous density-zero upper bound for \(K=o(u/\log u)\) in [SPARSE-FIBONACCI-PREFIX.md](../../prescribed-minimum/SPARSE-FIBONACCI-PREFIX.md). There remains a factor \(\log u\) between the lower and upper scales; no assertion that the full set has density one is justified by this second-moment estimate.

## 3. An asymptotic and sharp support scale when the Catalan number is odd

Now restrict to odd Catalan numbers only, with \(2\le s\le K=K(X)\). Legendre's binary valuation formula gives \(v_2(C_t)=s_2(t+1)-1\), so the odd rows are exactly \(t=2^j-1\), \(j\ge1\). On either target parity \(e\) the Fibonacci number must have the same parity as the target, since the other two summands are odd. Write \(A_e(K)=\#\{2\le s\le K:F_s\equiv e\bmod2\}\), allowing \(A_e(K)=0\). The odd row count through \(C_t\le X\) is \(J_X=u/\log2+O(1)\), because \(2^{t-1}\le C_t\le4^t\). For every fixed \(0<\theta<1\), restricting to \(C_t\le X^\theta\) changes this by only \(O_\theta(1)\) rows.

A sharper elementary collision observation applies here. For \(2\le s<s'\le K\), \(D=F_{s'}-F_s>0\) implies \(D<F_{s'}\le3D\) (use the adjacent gap \(F_{s'-2}\)). Since consecutive registered Fibonacci values have ratio at least \(3/2\), each positive \(D\) has at most three ordered increasing Fibonacci pairs giving it. Distinct positive Catalans have ratio at least two, so equality \(F_s+C_t=F_{s'}+C_{t'}\), \(t>t'\), requires \(C_t\le 2D\le2F_K\). Only \(O(\log(2K))\) odd Catalan rows have this size. There are therefore \(O((\log(2K))^2)\) unordered equal-shift pairs, uniformly in \(X\) and parity. Equal rows or equal Fibonacci values alone cannot give a nontrivial collision. This bounds the duplicate excess as well as the number of shifts with any duplicate.

For every \(K=o(L/u)\), and either parity with \(A_e(K)>0\), the number of integers in \([X/2,X]\) of that parity with an odd-Catalan witness using \(s\le K\) is
\[
(1+o(1))\,\frac{X\,A_e(K)\,u}{2L\log2}. \tag{4}
\]
The same asymptotic counts integers having **exactly one indexed triple within this restricted family**. Further even-Catalan witnesses, or witnesses with larger Fibonacci indices, are unrestricted. If \(A_e(K)=0\) the restricted count is identically zero.

To prove (4), let the set of shifts include all eligible positive odd-Catalan rows \(C_t\le X\) and discard \(h>X\) (these cannot give a prime witness). Since \(F_K=X^{o(1)}\), all except \(O(1)\) rows have \(C_t\le X^{1/4}\), and these retained shifts are \(O(X^{1/4})\). The total number of distinct shifts, after the collision and edge losses, is \(H=(1+o(1)) A_e(K)u/\log2\). This holds uniformly: whenever \(A_e(K)>0\), \(A_e(K)\gg K\) with an absolute constant, and \((\log(2K))^2/K\) is bounded. The dyadic first moment is therefore \((1+o(1))XH/(2L)\) by PNT on the short shifts, with the \(O(A_e(K))\) edge shifts each costing at most \(\pi(X)=O(X/L)\). The proof of the off-diagonal part of (2) applies without the short-shift restriction (all shifts are between 1 and \(X\)), and bounds it by \(O(XH\,u(K+u)/L^2)=o(XH/L)\). For a nonnegative integer \(r\), \(0\le r-{\bf1}_{r>0}\le r(r-1)\), and the number with \(r\ge2\) is at most half the sum of \(r(r-1)\). Thus the support and the count with a single distinct shift both have the asserted asymptotic. Shifts with multiple indexed pairs occur for at most \(O((\log(2K))^2)\) values of \(h\), and affect at most \(O(X(\log(2K))^2/L)=o(XH/L)\) targets. This proves the indexed assertion too.

At the critical scale \(K\sim\lambda L/u\) for any fixed \(\lambda>0\), take only the \(J\asymp u\) odd rows with \(C_t\le X^{1/4}\), and apply (2). It gives a positive fraction of either parity with a witness in the restricted family, with constants permitted to depend on \(\lambda\). Below that scale the support has density zero by (4), or directly by the first-moment bound. This sharp scale is quite different from the \(\log\log X\) sufficient prefix scale in (3), which allows all Catalan rows.

As a two-term corollary, the cumulative number of **even** \(v\le X\) with \(v=p+C_t\), \(p\) odd prime, is
\[
(1+o(1))\frac{X\log\log X}{\log2\,\log X};
\]
the same asymptotic counts those with exactly one such two-term representation. This follows directly by summing \(\pi(X-C_t)\) over the \(J_X\) odd rows (all but \(O(1)\) have \(C_t\le X^{1/4}\)), and bounding pair intersections by \(O(X J_X^2 u/L^2)=o(XJ_X/L)\) using the two-prime sieve and \(w(d)\ll u\) uniformly for \(0<|d|\le X\). The last bound follows by splitting the prime product at \(L^2\), using Mertens below and \(\sum_{q\mid d,q>L^2}1/q=O(1/(L u))\) above. This parity-specific statement is stronger than the earlier unsplit two-term support bound for this sparse even side.

## Verification and limits

The analytic inputs are the same ordinary PNT, Mertens/Chebyshev estimates, and uniform two-prime upper sieve already used in the earlier worker notes (Montgomery–Vaughan, *The large sieve*, Corollary 1, pp. 119–120, https://doi.org/10.1112/S0025579300004708). The already checked global shift multiplicity two is used only for (3) and the rectangular corollary, not for the explicit collision estimate for odd rows. The accompanying Python regression independently enumerates Catalan parity by recurrence and binomial formula, Fibonacci differences and equal-shift collisions by two inventories. It is not an independent analytic review or a Lean check. No universal positivity, finite counterexample, or publication is asserted.
