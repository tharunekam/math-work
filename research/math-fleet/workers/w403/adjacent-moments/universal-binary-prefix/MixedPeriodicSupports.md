# Arbitrarily many repetitions of a mixed binary support

Use the positive exponent convention of the registered adjacent-support problem. An original index \(i\) has weight \(2^{i+1}\). Let \(b\ge4\), \(B=2^b\), and let \(a\) be an odd integer with \(0<a<B/2\). In each of \(m\) successive length-\(b\) blocks, place marks at exactly the binary positions of \(a\). Translate the resulting set by \(R\), its least exponent, to obtain \(T\). Its greatest exponent is \(R+b(m-1)+\operatorname{bitlength}(a)-1\). The narrow range is exactly
\[
 R\ge b(m-1)+\operatorname{bitlength}(a).
\]
The zero at the end of the period separates consecutive copies. Internal runs and gaps have arbitrary lengths.

1. For every \(4\le b\le13\), every such mask with an adjacent pair and odd population, every odd \(m\ge1\), and every narrow \(R\), the exceptional moment of \(T\) differs from the ordinary moment of every finite odd-cardinality \(S\). The exact certificate covers **1,860** period masks. In particular it includes arbitrarily many repetitions of unequal successive runs of lengths two and three, in either order, and patterns with singletons.
2. At arbitrary \(b\), set \(q=(B-1)/\gcd(B-1,3a^2)\). If \(q>b\), the same exclusion holds when
\[
 m\ge\left\lceil\frac{2qb(q+6)}{q-b}\right\rceil .
\]
Here the proof excludes every finite \(S\), with no parity requirement, for \(|T|\ge5\). The bound applies to every mask coprime to \(B-1\), since then \(q\ge(B-1)/3>b\). The first assertion covers all repetitions in its stated widths regardless of this denominator test.

The earlier repeated-run result treats an initial consecutive run followed by runs of any one fixed length. Its bounds are stronger on that family and allow arbitrary run lengths. The statements here concern repeated mixed words. They give no conclusion for shifts outside the narrow range. [Earlier repeated-run theorem](https://github.com/tharunekam/math-work/blob/da6f411b31bf5169aaf77989af7422f4cfb3d3ed/research/math-fleet/workers/w403/adjacent-moments/run-separation/UniversalRepeatedRuns.md)

## Linear and quadratic forced ordinary digits

Write \(\operatorname{pc}(z)\) for binary population and \(\sigma(z)=\sum_{j\in\operatorname{bits}(z)}4^j\). Set \(X=B^m\), \(A=a(X-1)/(B-1)\), \(h=\lfloor3a/B\rfloor\), \(v=3a-hB\), and \(c=v+h\). We have \(h\in\{0,1\}\), \(c<B\). The digits of \(3A\) in base \(B\) are \(v\), then \(m-1\) copies of \(c\), then \(h\). Put \(n_0=\operatorname{pc}(a)\), \(p=\operatorname{pc}(c)\), \(p_0=\operatorname{pc}(v)-p+h\). Addition of a single bit increases population by at most one, so \(0\le p_0\le b+1\). The source cardinality is \(n=mn_0\), and the linear ordinary prefix has \(mp+p_0\) marks.

The established quadratic prefix theorem forces both \(R+\operatorname{bits}(3A)\) and \(2R+\operatorname{bits}(D(A)\bmod 2^{R+1})\), where \(D(A)=\sigma(3A)-6\sigma(A)-3A^2\). These supports are disjoint. The linear prefix is below \(2R+2\) and the quadratic coefficient is divisible by four. Summing the squared block digits gives \(D(A)\equiv\delta\bmod B^m\), with the odd-denominator fraction
\[
 \delta=\sigma(v)-\sigma(c)+
 \frac{6\sigma(a)-\sigma(c)}{B^2-1}
 -\frac{3a^2}{(B-1)^2}.
\]
Indeed \(\sigma(A)=\sigma(a)(X^2-1)/(B^2-1)\) and \(\sigma(3A)=\sigma(v)-\sigma(c)+\sigma(c)(X^2-1)/(B^2-1)+hX^2\). Rational congruences here use the inverse of the odd denominator modulo the indicated power of two. [Earlier quadratic coefficient and valuation](https://github.com/tharunekam/math-work/blob/263b8d98bfd68d486dcb973565675e941d51b4e7/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/MaskDistribution.md)

Let \(z_m\) be the population of the first \(bm\) digits of \(\delta\), starting at the least significant bit. Suppose
\[
 \lambda_m=(p-n_0)m+p_0+z_m\ \ge 3b.
\]
At most \(b\) of these digits lie beyond the available \(R+1\) bits. Retain the other \(z\) ones. The cardinality surplus of the resulting forced ordinary marks over \(n\) is \(\lambda=(p-n_0)m+p_0+z\ge2b\).

Their exponent sum exceeds the source sum by at least \(n\). To see this, put \(j_0=b(m-1)/2\). The sum of the unshifted source positions is at most \(mn_0 j_0+n(b-1)\). The sum of the unshifted linear ordinary positions is at least \(mpj_0\), by counting the whole-block offsets of the \(m-1\) copies of \(c\). Each retained quadratic position is at least \(2R\). The exponent difference is therefore at least
\[
 (\lambda+z)R+(p-n_0)mj_0-n(b-1)
 =\lambda(R+j_0)+z(R-j_0)-p_0j_0-n(b-1).
\]
Use \(j_0\le R/2\), \(p_0\le2b\), and \(n\le R\) to obtain the lower bound \(2bR-bR-(b-1)R=R\ge n\).

For the ordinary moment use the single summand formed by this forced subset. It is at least \(n!\,2^{\sum T+n}\). The exceptional moment is strictly less than \((n+2)!\,2^{\sum T}M/(2(M-1))\), \(M=2^R\), by the factorial leading estimate. Since \(M\ge 2^n\), \(2^n(M-1)/M\ge2^n-1\ge(n+1)(n+2)/2\) for \(n\ge5\). Equality of moments is impossible. [Leading estimate](https://github.com/tharunekam/math-work/blob/db762ecdf9c2fe0819f2ff222b0ad4120cb874b5/research/math-fleet/workers/w403/adjacent-moments/leading-term/LeadingMoment.md)

## Arbitrary widths

Write \(\delta=K/D\) in lowest terms with \(D>0\), and \(T_0=B^2\). The displayed formula gives \(D\mid(B-1)(T_0-1)\). Multiplication by \(T_0-1\) leaves fractional part \(-3a^2(B+1)/(B-1)\) modulo integers. Hence \(D/\gcd(D,T_0-1)=q\), since \(B+1\) is coprime to the odd integer \(B-1\). In particular \(q\mid B-1\).

Read base-\(T_0\) digits by starting at \(s=K\), taking \(d=(s/D)\bmod T_0\), and replacing \(s\) by \((s-Dd)/T_0\). Assume \(q>b\), so \(D>1\). After three such steps \(s\) lies strictly between \(-D\) and \(0\). In fact \(|K|<B^6\): the explicit expression gives \(|\delta|<B^2+5\), \(D<B^3\), and \(B\ge16\). After reading \(d_*\in[0,B^6)\) the state \((K-Dd_*)/B^6\) lies strictly between \(-D-1\) and \(1\) and remains coprime to \(D\). The open stationary interval is invariant under further updates.

Within that interval the state is determined by its residue modulo \(D\). As \((T_0-1)^2\) is divisible by \(D\), one has \(T_0^{-j}\equiv1-j(T_0-1)\pmod D\). The successive fractions \(\phi=-s/D\in(0,1)\) over \(q\) steps form an equally spaced coset modulo one. The output digit on a transition from \(\phi\) to \(\phi'\) is \(\lfloor T_0\phi'\rfloor\). At each of the \(2b\) binary positions at least \((q-1)/2\) digits have that bit set. Indeed doubling preserves equal spacing on this coset of odd size, and a half interval contains at least \((q-1)/2\) equally spaced points. Every complete \(2q\)-block segment after the first six base-\(B\) digits therefore contributes at least \(b(q-1)\) ones.

To bound the linear loss, perform binary addition of \(a\), its one-place cyclic shift, and the incoming carry \(h\). The top bit of \(a\) is zero and \(3a+h=c+hB\). The final carry equals the incoming carry. Summing the per-bit addition equations gives \(p=2n_0-\sum_i h_i\), where there are \(b\) binary carries. Also \(p\ge1\). Thus \(n_0-p\le\min(n_0-1,b-n_0)\le(b-1)/2\). Discarding at most \(2q\) unfinished base-\(B\) digits and the six initial digits yields
\[
 \lambda_m\ge \frac{q-b}{2q}\,m-b(q+3).
\]
The threshold in the second assertion makes this at least \(3b\). The preceding comparison finishes the proof.

## Every repetition through width thirteen

Run `node verify_mixed_periods.js` to reproduce the supplied JSON. The verifier exhausts every odd \(a<2^{b-1}\) having an internal adjacent pair and odd population. It checks the quadratic fraction against the direct integer expression at four repetition counts per mask, then reads its exact base-\(B\) digits, verifying equality of the states at positions \(6\) and \(6+2q\). Over each complete period it computes the exact increase of \(\lambda_m\). Each of the 1,860 increases is positive. For every phase it solves the resulting linear inequality in the number of whole periods to find the last \(m\) with \(\lambda_m<3b\), checking the first six positions separately. All such cases, including even \(m\), have \(mn_0\le917\). In the registered case \(m\) is odd. The independently completed all-narrow theorem through exceptional cardinality ten million covers these remaining sizes for arbitrary odd ordinary support. This establishes the first assertion. The new packet is an arithmetic proof and an executable finite certificate. [Prior all-narrow finite-cardinality theorem](https://github.com/tharunekam/math-work/blob/9d587bb265e0f3e9732af5b1f9f7b123078a4305/research/math-fleet/workers/w403/adjacent-moments/leading-term/NarrowTenMillion.md)

The registered adjacent-support problem is due to @kamijyojapan. @RoaringRagnar supplied the weighted-subset representation. Earlier W403 work proved the quadratic decoder, the one-run repeated family, and the narrow finite-cardinality theorem used above. The unrestricted registered H1 remains open. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
