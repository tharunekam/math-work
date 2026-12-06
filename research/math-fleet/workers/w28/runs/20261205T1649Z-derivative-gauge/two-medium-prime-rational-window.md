# A fixed power gain for a rational window containing two medium prime marks

Let \(x\in(0,1)\) be a nonattained rational, let \(H=1/h\), and fix \(1/5<a<b<1\). In the ordinary independent prime model \(X=\prod_p(1-1/p)^{B_p}\), \(\Pr(B_p=1)=1/p\), one has for some \(\delta(a,b)>0\)
\[
 \Pr\bigl(|X-x|\le h,\ \sum_{H^a\le p\le H^b}B_p\ge2\bigr)
 \ll_{x,a,b} H^{-1/2-\delta(a,b)}. \tag{1}
\]
The same estimate holds at fixed \(A\) for every finite prefix ending at \(Z\le H^A\), counting only marks present in the prefix. The one-mark version holds if \(1/3<a<b<1\). This gives a fixed gain in the stated sectors, whereas the companion global result saves a power of \(\log H\) below the square root. It does not control the complement with at most one mark in the two-mark band.

Use the unconditional rational estimate that the mass of a prefix in \([x-C/Q,x+C/Q]\) is \(O_{x,A,a,C}(Q^{-1/2})\) for \(Q\ge H^a/2\) and \(Z\le H^A\). This follows immediately from the companion logarithmic improvement at scale \(C/Q\), since \(H^A\) is then at most a fixed power of \(Q\). Every deletion below leaves a label \(u\); after dropping the conditions of disjointness, summing its weight \(V(Z)/\varphi(u)\) in this larger window is bounded by that unconditional estimate. The odds for the deleted primes remain \(1/(p-1)\). Multiple counting only increases the upper bound.

For one dyad \(p\asymp Q\), the hit requires \(|R_u-x|\ll_x1/Q\), where \(R_w=\varphi(w)/w\). For each \(u\) the admissible \(p\)'s lie in an interval of length \(O_x(hQ^2)\) by monotonicity of \(1-1/p\). Thus the probability is
\[
 \ll (Q^{-1}+hQ)Q^{-1/2}. \tag{2}
\]
It has a power gain over \(H^{-1/2}\) whenever \(\log Q/\log H\) stays in a compact subinterval of \((1/3,1)\).

For two distinct deleted primes \(p\asymp U,\ q\asymp V,\ U\le V\), the residual window is \(|R_u-x|\ll_x1/U\). Values \(R_{pq}\) in its required interval of length \(O_x(h)\) are separated by \(\gg(UV)^{-2}\): the squarefree labels give distinct rational values with reduced denominator at most \(4UV\). There are at most two orderings per label. Hence the two-mark probability per pair of dyads is at most
\[
 C\bigl((UV)^{-1}+hUV\bigr)U^{-1/2}. \tag{3}
\]
Write \(\alpha=\log U/\log H,\ \beta=\log V/\log H\); factors bounded by 2 in these conventions are harmless. Its two exponents of decay are \(3\alpha/2+\beta\) and \(1-\alpha/2-\beta\).

Fix small \(\eta>0\), for instance less than \(\min((a-1/5)/20,(1-b)/20,1/2000)\). If \(\beta\ge1/3+\eta\), use (2). If \(\beta\le1/3+\eta\) and \(\alpha\le1/3-4\eta\), the first exponent in (3) is at least \(5a/2-o(1)>1/2\) and the second at least \(1/2+\eta\). It remains to handle both primes within the exponents \([1/3-4\eta,1/3+\eta]\).

## The two-prime lattice estimate at exponent one third

Put \(N=H^{1/3}\), \(M=H^{5\eta}\), so all relevant primes belong to \([N/M,NM]\) for sufficiently large \(H\). Fix a retained \(u\) permitting a hit and put \(t=x/R_u\), \(v=1-t\). From \(|R_{pq}-t|\ll_x h\) one gets \(v\asymp_{x}[1/p+1/q]\) at each candidate pair (in particular \(v>0\)), hence \(c/(NM)\le v\le CM/N\). Each candidate satisfies
\[
 |(vp-1)q-(p-1)|\le C_x h p q,\qquad
 cM^{-2}\le vp-1\le CM^2 .
\]
Here \(h q=o(1)\) uniformly, so the first inequality implies \(vp-1\asymp p/q\). In particular
\[
 |q-f(p)|\le \Delta=C_xN^{-1}M^2,\qquad
 f(p)=\frac{p-1}{vp-1}.
\]
Restrict the real \(p\) interval by the displayed lower and upper bounds on \(vp-1\). Throughout it
\[
 c N^{-1}M^{-7}\le f''(p)
   =\frac{2v(1-v)}{(vp-1)^3}\le C N^{-1} M^7.
\]

Divide the interval into blocks of length \(D=c_0 N^{1/3}M^{-7/3}\), with \(c_0\) fixed sufficiently small. The doubled area of any triangle of candidate lattice points in one block is
\(O(D^3 N^{-1}M^7+D\Delta)<1\), by the second-order mean value bound and the vertical errors. An integer triangle with nonzero area has doubled area at least one. Thus all points in a block are collinear. Also \(2\Delta<1\), so for each integer \(p\) there is at most one \(q\). A line can meet this thickened graph at only \(O(1+M^{9/2})\) integer abscissae: subtract its affine equation from \(f\). The set where the result has absolute value at most \(\Delta\) is the union of at most two intervals by convexity. On each interval, the midpoint second-difference inequality for the lower curvature \(cN^{-1}M^{-7}\) bounds its length by \(O(\sqrt{\Delta N M^7})\). The cases of at most two points in the block satisfy the same bound.

There are \(O(N^{2/3}M^{10/3})\) blocks and consequently \(O(N^{2/3}M^8)\) possible integer pairs in the entire zone. This elementary bound permits all integers, so needs no short-interval prime distribution input. The two prime odds contribute \(O(M^2/N^2)\) per pair. The retained \(u\) lies within \(O_x(M/N)\) of \(x\) in ratio, and the rational prefix bound there is \(O((M/N)^{1/2})\). The resulting probability is
\[
 \ll N^{-11/6}M^{21/2}=H^{-11/18+(105/2)\eta}.
\]
This exceeds the required decay exponent \(1/2\) for the chosen range of \(\eta\). Summing (2) and (3) over \(O((\log H)^2)\) pairs of dyads costs any arbitrarily small fixed power. For the full product take \(Z=H^3\); the expected loss from later primes is \(O(H^{-3})\), so enlarging the window by a constant factor suffices outside an \(O(H^{-2})\) event. All marked primes are below this cutoff. This proves (1).
