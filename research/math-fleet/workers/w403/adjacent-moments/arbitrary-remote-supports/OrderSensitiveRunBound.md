# An order-sensitive factorial gap and 471,276-run narrow exclusion

Let \(S,T\) be finite sets of distinct positive **weight exponents**, with odd cardinalities \(c=|S|\) and \(n=|T|\ge5\). A canonical index \(i\) gives exponent \(i+1\). For every shape, a collision \(W_1(S)=W_3(T)\) forces both least exponents to agree; write that exponent as \(R\) and set \(M=2^R\).

**General comparison.** Put \(p=\min(c,n+2)\), \(q=\max(c,n+2)\), and, for \(p<q\),
\[
 U=\operatorname{oddpart}(q!/p!),\qquad A=pM,\qquad B=qM.
\]
If \(A>2\), equality is impossible whenever
\[
 \boxed{\,U(2B-A+2)\le(A-2)(B+1)\,}. \tag{1}
\]
In particular, \(2U\le pM-2\) suffices. There is no upper bound on either order, either height, or the distance between marks. The equal terminal case \(c=n+2\) is already excluded at all heights by [@YizhiJiao's canonical theorem](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean).

**Actual narrow residual.** If \(T\subseteq[R,2R)\) has at most **471,276 maximal consecutive runs**, or the binary carry count below is at most **471,275**, then \(W_1(S)\ne W_3(T)\), with unrestricted \(c\) and unrestricted ordinary height. This strengthens the previous 468,747 cutoff. The number of marks in the runs is unbounded. Adjacency need not be assumed.

The earlier [UnboundedRuns.md](../leading-term/UnboundedRuns.md) introduced the carry argument and the odd-part separation \(U<M\), and [NarrowTenMillion.md](../leading-term/NarrowTenMillion.md) already excludes all narrow \(n\le10,000,001\). The new work here is the weighted comparison (1) and the directed induction with the higher run thresholds. The individual bounded examples below illustrate the comparison and are not claimed as new cases of the underlying conjecture. The source question and moment representation retain the credits of @kamijyojapan and @RoaringRagnar. The ordinary/exceptional comparisons were developed with the root agent and independently reviewed by the descent agent.

## The common least weight improves the relative comparison

An ordinary leading term is \(c!\,2^{\sum S}\); an exceptional leading term is \((n+2)!\,2^{\sum T}/2\). For either side write \(C_h\) for its full positive moment divided by its leading term, with terminal order \(h=c\) or \(n+2\). The [earlier weighted leading estimate](CardinalityStrip2001.md) is
\[
 1+\frac1{hM}\le C_h<\frac{hM}{hM-2}\qquad(hM>2).
\]
Indeed the mandatory minimum weight gives the first lower correction \(1/(hM)\). All reciprocal weights have total less than \(2/M\), and \(i!h^{\underline i}\ge h^i\) bounds the complement expansion by a geometric series. The common least exponent follows from the least occupied singleton having the unique smallest valuation; both initial orders 1 and 3 are odd.

The upper bound decreases with \(h\), and the guaranteed lower bound does too. In either orientation this gives
\[
 \max(C_c/C_{n+2},C_{n+2}/C_c)
 <\frac{AB}{(A-2)(B+1)}
 =1+\frac{2B-A+2}{(A-2)(B+1)}.
\]
In a collision that maximum is also the multiplicative distance of the odd integer \(U\) from a power of two, taking the larger quantity over the smaller. The \(q-p\) consecutive factors include an odd number greater than one, hence \(U\ge3\). Above \(U\) the distance has excess at least \(1/U\); below \(U\) it has excess at least \(1/2^j>1/U\), with nonpositive powers immediate as well. This proves (1), with equality of the integer test allowed because the correction comparison is strict. Dropping the lower correction yields the weaker but convenient \(2U\le A-2\).

For a narrow exceptional support \(R\ge n\). A simple sufficient criterion at unequal orders is
\[
             2q^{q-p}\le p2^n-2.
\]
In particular every fixed terminal gap is excluded for sufficiently large \(n\). More generally, for every fixed \(0<\epsilon<1\), the centered band
\[
 0<|c-(n+2)|\le(1-\epsilon)n/\log_2 n
\]
is excluded for all sufficiently large \(n\): here \(p,q=n+O(n/\log n)\), and \((q-p)\log_2 q\le(1-\epsilon+o(1))n\). The earlier odd-part argument already gave centered bands of this order of growth. Formula (1) improves the explicit test, not that asymptotic order.

For example, the weaker \(2U\) test alone and the canonical equal-order theorem exclude every odd \(c\) in \([85,121]\) at \(n=101\), \([891,1113]\) at \(n=1001\), and \([1803,2205]\) at \(n=2003\). These \(n\) are already completely covered by earlier work.

To distinguish the two tests at unbounded orders, set \(n=8m+1,\ c=10m+3,\ m\ge256\), and take \(R=\lfloor\log_2 U\rfloor\). The \(2m\) factorial factors contain \(m\) odd integers at least \(n\); thus \(U\ge n^m\), \(R\ge n\), and a narrow window has room for \(n\) distinct marks. Here \(M\le U<2M\): the previous sufficient test \(U<M\) does not apply, whereas \(2U<4M\le pM-2\) does. This is a separation of the tests, not an assertion that every such support evades all other prior theorems.

## Passing from a terminal gap to a run bound

Let \(r\) be the number of exceptional maximal runs, \(u\) the number of singleton runs, and \(j\) the number of inter-run gaps with one missing position. On tripling each run mask separately the raw pieces have \(n+u\) bits with multiplicities. Write \(P\) for the positions in the complete tripled mask and
\[
                g=n+u-|P|
\]
for its total number of elementary binary carries. All of \(P\) is forced into the ordinary support. Let \(h\) be the number of ordinary marks outside \(P\). The [existing carry proof](../leading-term/UnboundedRuns.md) excludes \(u+2h\ge2g\) and proves \(c=n+u-g+h,\ g-u\le j\). In the remaining case put \(d=|c-(n+2)|>0\), an even integer.

If \(c=n+2-d\), then
\[
 d=2+g-u-h\le g+2,\qquad d\le j+2\le r+1,\qquad R\ge n+d-2.
\]
Indeed the window contains at least \(j\) missing positions. If \(c=n+2+d\), then \(d<u/2-2\) and \(d<g\). Thus \(u>2d+4\), and the at least \(r-1\ge u-1\) missing positions give
\[
                          R\ge n+2d+4.
\]
Consequently \(r\le471,276\) or \(g\le471,275\) implies \(d\le471,276\) in either orientation: the only apparent excess is 471,277, which is odd.

Write \(z=n+2\) and \(D\) for the product of the \(d\) consecutive factorial factors. Since \(d!\mid D\), the formula \(v_2(d!)=d-\operatorname{popcount}(d)\) gives
\[
 U\le(d+1)D/2^d .
\]
Here \(2^{\operatorname{popcount}(d)}\le d+1\). With \(2U\le(p-1)2^R\) the weaker criterion of section 1 applies, since \(M\ge2\).

For \(c=z-d\), it therefore suffices that
\[
        8(d+1) z^{\underline d}
                  \le (z-d-1)2^{n+2d}. \tag{2}
\]
For \(c=z+d\), it suffices that
\[
        (d+1)(z+1)^{\overline d}
                  \le (z-1)2^{n+3d+3}. \tag{3}
\]
The rising product in (3) is \((z+1)\cdots(z+d)\). The lower bounds on \(R\) explain the different powers of two.

## Two exact base comparisons suffice

The earlier ten-million theorem covers all odd \(n\le10,000,001\). For \(n\ge n_0=10,000,003\) and \(2\le d\le d_0=471,276\), each left/right ratio in (2)–(3) is increasing in \(d\). In (2) its successive ratio is
\[
 \frac{d+2}{d+1}\frac{z-d}{4}\frac{z-d-1}{z-d-2}>1,
\]
and in (3) it is
\[
 \frac{d+2}{d+1}\frac{z+d+1}{8}>1.
\]
At fixed \(d\), increasing \(n\) by one multiplies the falling or rising product by \((z+1)/(z-d+1)\) or \((z+d+1)/(z+1)\), respectively. Both are less than two in the displayed range; at the same time each right-hand-side power doubles and its linear factor increases. Thus it is enough to check \(n_0,d_0\).

At this corner the exact left/right bit lengths are \(10,942,559/10,942,579\) for (2) and \(10,974,610/11,413,858\) for (3). More precisely, \(\lfloor\log_2(\mathrm{RHS}/\mathrm{LHS})\rfloor\) is respectively **20** and **439,247**. A balanced product tree computes both actual integers. A second implementation separately multiplies one factor at a time with outward-rounded 120-bit integer mantissas and proves the same comparisons without constructing the exact products. The output records the two mantissa endpoints and exponents. No extension of the old factorial census is used.

Run the [standalone Node verifier](verify_order_sensitive_run_bound.cjs) to reproduce [the receipt](order-sensitive-run-bound-check.json). It additionally checks 1,024 individual moment corrections and 65,515 common-minimum pairs of literal subset moments, as well as the finite centered-band examples.

This is a sufficient-condition theorem for the existing exact registered H2. Narrow supports with more runs and carries and large enough order gap remain possible under this argument; the wide H1 residual remains unrestricted. No new signed submission or original-checker acceptance is asserted.
