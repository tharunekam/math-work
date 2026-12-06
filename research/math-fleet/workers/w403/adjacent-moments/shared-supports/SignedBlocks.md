# Long periodic intervals are impossible at any fixed terminal-order gap

Fix a positive integer \(G\) and consider hypothetical collisions of the two factorial moments with finite odd support sizes \(c=|S|\), \(n=|T|\), and \(g=|c-n-2|\le G\). Write \(p=\min(c,n+2)\), and let \(\delta_i\) be the ordinary occupancy minus the exceptional occupancy at positive exponent \(i\), taking values in \(\{-1,0,1\}\). For every fixed \(L\) and \(\epsilon>0\), once \(p\) is sufficiently large, **no interval of length \(\epsilon\log_2 p\) in the first \(\lfloor\log_2 p\rfloor\) positions has \(\delta_i\) periodic of period at most \(L\)**. The thresholds in this result are qualitative.

Consequently the common minimum \(R\) is \(o(\log p)\) on any sequence of such collisions with \(p\to\infty\). In every subinterval occupying a fixed positive fraction of the first \(\log_2 p\) positions, the number of signed occupancy changes must tend to infinity. In particular, **for every fixed \(k\), only finitely many cardinality pairs can admit any collision with \(|S\mathbin{\triangle}T|\le k\)**. This has no restriction on the heights of the disagreements or shared marks. It does not identify the finite exceptional orders. [Exact unrestricted single-exchange result](SingleExchange.md) · [Effective result for bounded disagreement span](CommonCompletion.md)

## Reducing to the binary digits of an algebraic number

The coincident-order case \(g=0\) has already been excluded by the canonical theorem. For a sequence of unbounded orders, pass to one fixed positive even \(g\) and one assignment of the shorter and longer terminal orders to the ordinary and exceptional sides. Use \(q=p+g\), \(P=(p+1)\cdots(p+g)\) and \(K=2^J\), with \(K A_p=P A_q\) as in the preceding paper. For the side with terminal order \(v\), \(r_v\) denotes the sum of its reciprocal weights and \(A_v\) the full moment divided by its leading monomial. Uniformly over all supports,
\[
 0\le A_v-1-r_v/v\le 1/(v(v-1)),\qquad 0\le r_v<1 .
\]
Let \(D=r_p-r_q=\pm\sum_{i\ge1}\delta_i2^{-i}\). It has \(|D|<1/2\) because the common least exponent cancels. Expanding the two normalized moments and the finite product gives
\[
 K=p^g\left(1+\frac{g(g+1)/2-D}{p}+O_g(p^{-2})\right),
 \qquad
 2^{J/g}=p+\frac{g+1}{2}-D/g+O_g(p^{-1}). \tag{1}
\]
The constants are independent of all support data: replacing \(1/q\) by \(1/p\) costs \(O_g(p^{-2})\), the product expansion has fixed degree \(g\), and the real \(g\)-th root has a bounded second derivative near 1. [Normalized moment bounds](CommonCompletion.md) · [Canonical equal-order exclusion](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145)

Write \(J=gm+b\) with \(0\le b<g\). If \(b=0\), the left side of (1) is an integer, whereas the right side without its error lies within \(1/(2g)\le1/4\) of a half-integer. Thus this case cannot occur for sufficiently large \(p\). Otherwise pass to a fixed \(b\). The number \(\xi=2g\,2^{b/g}\) is algebraic and irrational: a rational \(g\)-th root of \(2^b\) would have integer 2-adic valuation \(b/g\). We have \(m=\log_2p+O_g(1)\), and (1) now reads
\[
 \xi\,2^m=N-2D+O_g(2^{-m}),\qquad N=2gp+g(g+1)\in\mathbb Z . \tag{2}
\]

## The dyadic approximation

Suppose \(u<i\le v\) is a periodic block of the signed occupancy sequence, with period \(1\le l\le L\), \(0\le u<v\le m\). Replace its continuation after \(v\) by the infinite repetition of the same \(l\) digits and keep every preceding digit. The resulting value \(\widetilde D\) has denominator dividing \(2^u(2^l-1)\), by the finite geometric sum. Since both signed streams have digits of absolute value at most one,
\[
 |D-\widetilde D|\le 2^{1-v}.
\]
Together with (2), this yields an integer \(A\) satisfying
\[
 \left|(2^l-1)\xi-\frac{A}{2^{m+u}}\right|
 \le C_{g,L}\,2^{-(m+v)} .
\]
If \(v-u\ge\epsilon m\), then \(m+v\ge (1+\epsilon/2)(m+u)\). For large \(m\) the constant can be absorbed to give exponent \(1+\epsilon/3\). Ridout's theorem says that an algebraic irrational has only finitely many such approximations with denominators restricted to powers of two. There are finitely many possible \(l,b,g\). Passing to one fixed triple would contradict Ridout, since \((2^l-1)\xi\) remains algebraic irrational. Replacing \(m\) by \(\lfloor\log_2p\rfloor\) in the interval endpoints changes only a bounded number of positions. [Yann Bugeaud, *Quantitative versions of the Subspace Theorem and applications*, Journal de Théorie des Nombres de Bordeaux 23 (2011), §2, formula (2.2)](https://doi.org/10.5802/jtnb.749)

A bound \(k\) on the number of disagreements also bounds \(g\le k+2\) and leaves a constant zero block of length at least \((m-k)/(k+1)\) among the first \(m\) positions. This proves the finite-cardinality conclusion. The same argument applies with bounded \(g\) and bounded number of constant-sign runs, even when each run is arbitrarily long. These consequences use no distribution hypothesis on binary expansions.

The accompanying exact rational replay checks the sign and first-order coefficient in (1) at several scales, using integer powers in place of numerical roots. It separately checks the numerator, denominator and error of periodic replacement in (2). The asymptotic obstruction uses the cited theorem. [Arithmetic replay](verify_signed_blocks.cjs) · [Exact output](signed-block-check.json)
