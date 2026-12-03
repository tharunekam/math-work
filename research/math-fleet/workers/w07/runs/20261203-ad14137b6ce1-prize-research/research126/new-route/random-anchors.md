# Extracting cliques from smooth rectangles and the uniform sampling barrier

Let \(S\) consist of \(k\ge1\) primes and call a positive integer smooth here when its prime factors all lie in \(S\). Suppose the entire rectangle \(X+Y\) is smooth, with \(X,Y\) finite positive integer sets. For any integer \(d\), take \(Z_d=X\cap(Y+d)\). Then

\[
 A_d=\{2z-d:z\in Z_d\}
\]

is a genuine positive integer clique on \(|Z_d|\) vertices for the prime set \(S\cup\{2\}\). Positivity follows from \(2z-d=z+(z-d)>0\). The sum indexed by \(z,w\) equals \(2(z+(w-d))\). This applies even to diagonal sums. Thus a rectangle with a large intersection after translation suffices for an actual clique. In particular one can extract at least \(\lceil |X||Y|/|X-Y|\rceil\) vertices by averaging the translation, or at least \(\lceil\sum_d |Z_d|^2/(|X||Y|)\rceil\). A very large long side gives no conclusion of this size without translation overlap.

Here is a limit of uniform common-neighbor sampling in the high-height regime relevant to the question. Fix \(S\) before sampling, put \(y=\max(3,p_k)\), where \(p_k\) is the \(k\)-th prime in increasing order, and use two copies of \([1,H]\) joined when \(x+z\) is smooth. If \(\log H/\log y\) exceeds a sufficiently large absolute constant, sampling \(r\ge16\log y\) vertices uniformly on one side has expected common-neighbor cardinality at most \(1/H\). This holds with or without replacement (assume \(r\le H\) without replacement).

To see this, every degree is at most \(\Psi(2H,y)\), the number of integers up to \(2H\) with all prime factors at most \(y\). In fact, replace the \(j\)-th smallest prime of \(S\) in each smooth integer by the \(j\)-th prime; the map is injective and can only reduce the integer. The following elementary estimate has an absolute constant:

\[
 \Psi(X,y)/X\le C\exp(-\log X/(4\log y))\qquad(X\ge2,\ y\ge3).
\]

For integral \(X\), choose \(M\) uniformly in \([1,X]\), and write \(M_y\) for its largest \(y\)-smooth divisor. Take \(\alpha=1/(2\log y)\). Define a multiplicative function supported on \(y\)-smooth integers by \(g(1)=1\) and \(g(p^e)=p^{\alpha e}-p^{\alpha(e-1)}\) for \(e\ge1,p\le y\). Then \(M_y^\alpha=\sum_{d\mid M} g(d)\). Positivity gives

\[
 \mathbb E[M_y^\alpha]\le\sum_{d\ge1}g(d)/d
 =\prod_{p\le y}\frac{1-p^{-1}}{1-p^{-1+\alpha}}\le C_0.
\]

Indeed each log factor is at most \((p^\alpha-1)/(p(1-p^{-1+\alpha}))\ll \alpha\log(p)/p\), as \(p^\alpha\le e^{1/2}\) and \(\alpha\le1/(2\log3)<1/2\). The classical elementary Chebyshev bound \(\sum_{p\le y}(\log p)/p\ll\log y\) now suffices. At most \(\sqrt X\) integers are at most \(\sqrt X\); for the remaining smooth integers \(M_y^\alpha>X^{\alpha/2}\). Markov's inequality proves the estimate, after adjusting the constant. Only integral \(X=2H\) is used.

Write \(u=\log H/\log y\). For \(u\) exceeding an absolute constant, all degrees are therefore at most \(H\exp(-u/8)\). Each specific opposite-side vertex is a common neighbor with probability at most \(\exp(-ru/8)\), including the case of sampling without replacement. Thus the expectation is at most \(H\exp(-ru/8)\le1/H\). By Markov's inequality the same bound applies to the chance of even one common neighbor.

For a hypothetical little-o witness, the existing primitive-height obstruction forces the containing interval height to be superpolynomial in its cardinality while \(p_k=O(n)\). This puts the full interval in precisely the displayed high-height regime. Uniform sampling there cannot typically return even one common neighbor for a logarithmic number of random rows. This probability bound leaves exceptional choices, prime sets selected after seeing the rows, weighted or structured hosts, and any deterministic search for a correlated rectangle entirely open. In particular it cannot show that an admissible clique does not exist, and it poses no contradiction to the existential rectangular constructions of Erdős, Stewart, and Tijdeman.
