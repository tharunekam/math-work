# A linear counting law for all successful supports of a fixed exceptional cardinality

Let \(W_d(T)=\sum_{I\subseteq T}(d)_{|I|}2^{\sum I}\) for distinct positive integer exponents. Fix \(n\ge1\). Count all sets \(T\) with \(|T|=n\), \(\max T\le X\), and \(W_3(T)=W_1(S)\) for an arbitrary finite ordinary support \(S\). Write the count as \(N_n(X)\). The low-bit decoder makes \(S\) unique. Then
\[
 N_n(X)=c_n X+
 O_n\!\left(X^{1/3}(1+\log X)^{2n/3}\right)
\]
for an effectively computable nonnegative rational \(c_n\). The same statement, with its own rational coefficient, holds when both cardinalities must be odd and \(T\) must contain adjacent exponents. Subtracting one from each exponent translates this last version to @kamijyojapan's registered adjacent-support target using @RoaringRagnar's moment representation.

All linear growth comes from finitely many exact affine rays with ordinary cardinality in the previously proved strict strip \((n+2)/2<m<2(n+2)\). Each such ray gives actual numerical equalities for its eligible integral parameters. Outside these finitely many rays the error bound above counts all successful supports, with unrestricted heights and ordinary cardinalities. This permits isolated solutions and does not determine whether a positive coefficient occurs at any particular \(n\).

The new point is that two collisions of **the same full orders** cannot first differ far out in the binary mask once the ordinary order is large. Earlier [rank-one work](RankOneCap.md) controls each fixed pair of orders. The earlier [velocity-dimension analysis](VelocityDimension.md) gave a half-power improvement for the unrestricted adjacent-support count. The exact [linear cardinality strip](LinearCardinalityStrip.md) and [2,001-band census](CardinalityStrip2001.md) already show that no affine ray can occur for any fixed registered odd \(n\le2001\). Consequently \(c_n=0\) throughout that range and the present cube-root bound applies to the entire count even with unbounded ordinary order. The first-differing-bit technique in [RemoteShellUniqueness.md](RemoteShellUniqueness.md) compared local completions in a multiplicative window. Here equal ordinary orders remove any window restriction and any need for a long common low prefix.

## One full support per order and low mask

Set \(p=n+2\), let \(m=|S|\), and define
\[
 A_h(L)=\sum_{i=0}^{|L|}\frac{e_i(2^{-L})}{h^{\underline i}},
 \qquad h\ge |L|.
\]
Factoring the full monomial gives \(W_1(S)=m!2^{\sum S}A_m(S)\) and \(W_3(T)=(p!/2)2^{\sum T}A_p(T)\). For \(h\ge2\), \(1\le A_h\le h/(h-1)\) because the distinct reciprocal weights have total less than one and \(i!\,h^{\underline i}\ge h^i\). The remaining valid orders 0 and 1 also give \(A_h\le2\).

Take two different successful exceptional supports \(T,T'\) of order \(n\) with ordinary supports \(S,S'\) of the same order \(m>32p2^n\). Assume \(T,T'\) have identical bits at exponents \(1,\ldots,n+4\). At their first subsequent difference \(f\ge n+5\), put \(x=2^{-f}\). The ordinary supports agree below \(f\) because the exceptional moments are congruent modulo \(2^f\) and each next ordinary bit has odd insertion multiplier. Moreover
\[
 \frac{A_m(S)}{A_m(S')}=\frac{A_p(T)}{A_p(T')}.
\]
Indeed the factorials cancel between the two original equalities. The ratio of the two cross-products of normalized factors is a power of two, and both cross-products lie in \([1,\frac m{m-1}\frac p{p-1}]\subset[1,2)\).

For a common low prefix \(B\) and a high tail \(U\) of reciprocal mass \(w\le 2x\), expansion by the number of new factors gives
\[
 A_h(B\cup U)=A_h(B)+\frac{A_{h-1}(B)}h\,w+
 \sum_{i=2}^{|U|}\frac{e_i(2^{-U})A_{h-i}(B)}{h^{\underline i}}.
\]
Where the tail is empty only the constant occurs. For \(h\ge2\) every coefficient in the sum is nonnegative, and the remainder is at most \(2(w/h)^2/(1-w/h)\le16x^2/h^2\). The entire increase above the constant is at most \(2(w/h)/(1-w/h)\le8x/h\). In particular the common low ordinary prefix bounds the absolute and relative difference of the ordinary normalized factors by \(8x/m\).

Orient the two exceptional sets so that \(f\in T\). Its new reciprocal mass is at least \(x\). The other new tail has at most \(n\) bits strictly after \(f\), hence mass at most \(x(1-2^{-n})\). The difference of their exceptional normalized factors is at least
\[
       \frac{x}{p\,2^n}-\frac{16x^2}{p^2}
             \ \ge\ \frac{x}{2p\,2^n},
\]
since \(x\le 2^{-n-5}\). Their relative difference is at least \(x/(4p2^n)\), greater than the permissible ordinary difference. This proves that each pair consisting of the order \(m>32p2^n\) and the exceptional binary mask on the first \(n+4\) positions has at most **one entire successful exceptional support**, at any height and with any arrangement of its remaining marks.

There is also a deterministic bit decision for any prescribed maximum exponent. For fixed \(m,n\) at most one dyadic shift produces a constant \(\Lambda=m!2^s/(p!/2)\) for which \(\Lambda A_m(S)=A_p(T)\), by the same width bound. A viable \(\Lambda\) is less than 2. At an undecided exponent \(f\ge n+5\) compute the ordinary prefix \(L\) from the known exceptional bits below \(f\). The interval \(\Lambda[A_m(L), A_m(L)+8x/m]\) has length smaller than \(x/(2p2^n)\). The exceptional ranges for setting or omitting bit \(f\) have at least this separation, by the preceding expansion with the common exceptional prefix. Thus at most one bit can continue. At a finite cutoff, verify the resulting actual moment by the ordinary decoder.

## How many ordinary orders can occur?

Every success satisfies \(m(m+1)/2\le nX+\log_2(p!)\) by the full ordinary monomial and \(A_p\le2\). Thus \(m=O_n(\sqrt X)\). On a dyadic shell \(M\le m\le2M\), truncate the exceptional reciprocal bits after \(\lceil\log_2 M\rceil\). Their omitted mass is \(O(1/M)\), and \(A_m(S)=1+O(1/M)\). Taking base-two logarithms of the full moment equality gives
\[
     \operatorname{dist}(\log_2(m!)-\xi,\mathbb Z)\ll_n 1/M
\]
for some \(\xi=\log_2((p!/2)A_p(T_{\rm low}))\) in a set of \(K=O_n((1+\log M)^n)\) centers. These depend on \(n,M\), never on unknown high positions.

For clarity the order-counting argument is included. For \(1\le d\le D\le M\), two admissible orders \(m,m+d\) require \(G_d(m)=\log_2((m+1)\cdots(m+d))\) within \(O_n(1/M)\) of a center difference modulo one. This increasing function has consecutive increments exactly \(\log_2(1+d/(m+1))\asymp d/M\) and total variation \(O(d)\) on the shell. Each center difference therefore allows \(O_n(d)\) starts, including all integer translates of its window. Among consecutive admissible orders, gaps larger than \(D\) account for at most \(1+M/D\) starts. Shorter gaps account for \(O_n(K^2 D^2)\). Taking \(D\) of order \((M/K^2)^{1/3}\) for large \(M\) bounds the shell population by \(O_n(M^{2/3}(1+\log M)^{2n/3})\). Summing dyadic shells up to \(O_n(\sqrt X)\) and multiplying by the at most \(2^{n+4}\) possible low masks proves the stated error for all large ordinary orders.

## The two full orders of any infinite fixed-order family are within a factor of two

In fact let \(h=\max(m,n+2)\) and \(l=\min(m,n+2)\). If \(h>2l\), the pair \(m,n\) admits only finitely many successful supports at arbitrary height. This direct ordered-prefix proof is an alternative to the earlier [reciprocal-sum proof](LinearCardinalityStrip.md), which established the stronger strict strip including its boundary cases. The argument here shows directly why the possible next exponents admit finite branching, even when the values of the high positions are unrestricted.

Pass to a fixed dyadic phase in the full-monomial comparison, of which there are finitely many because \(1\le A_l,A_h\le2\). On the side with smaller terminal order \(l\) fix an exact ordered initial list of marks. Suppose two completions have next marks at \(f\) and at least \(f+D\). Both sides then share their low prefixes below \(f\): insertion in \(W_d\) at \(e\) changes its value by \(d\,2^eW_{d+1}\), with an odd multiplier for both \(d=1,3\). Write \(x=2^{-f}\). Throughout this argument the finite cardinalities are fixed and all error bounds are uniform in the shared low prefixes.

Measured relative to its common low constant, the smaller-order side of the pair has difference at least
\[
   \frac{x}{l}\bigl(1-O_l(2^{-D})-O_l(x)\bigr).
\]
The coefficient of a new reciprocal mass relative to the constant is \(A_{l-1}/(l A_l)\ge1/l\) whenever another mark is available. One tail has mass at least \(x\); the other has mass at most \(2^{1-D}x\). The quadratic remainder is \(O_l(x^2)\). Passing from this relative-to-base difference to the ratio of the two completed factors costs only \(O_l(x^2)\). For \(l=1\), an available mark entails an empty prefix and the expansion is exactly linear.

On the higher-order side the largest possible absolute difference in tail masses is at most \(2x\). Its relative change is therefore at most
\[
    \frac{2x}{h}\left(1+\frac{2}{h(h-2)}\right)+O_h(x^2).
\]
Indeed if another mark is possible, \(|L|\le h-1\); the difference \(A_{h-1}(L)-A_h(L)\) is at most \(1/[h(h-1)]\) from its linear term and \(1/[(h-1)(h-2)]\) from the higher terms of \(A_{h-1}\). Division by \(A_h\ge1\) gives the displayed bound. If all marks have already been used the change is zero.

For \(h\ge4\) and \(h>2l\) the last coefficient of \(x\) is strictly below \(1/l\), since \(2l\le h-1\) and \(2(h-1)<h(h-2)\). Choose \(D\) large enough and then \(f\ge F(h,l)\) large enough to separate the ratios, contrary to the shared dyadic phase. Among completions of any prescribed ordered list there are therefore only finitely many possible next exponents: the ones below \(F\), and a set of diameter less than \(D\) above \(F\) (choose its first element if nonempty). Induction on the fixed number of marks on this side leaves finitely many supports. The odd low-bit insertion law makes the support on the other side unique as well. The sole case \(h<4\) with \(h>2l\) is \(m=n=1\), which would require one power of two to be three times another.

## Why the leading coefficient is rational and effective

Only finitely many pairs \(m,n\) remain. Expand each moment equality as a fixed signed list of positive coefficients times powers of two with integer linear exponents in the sorted marks. Partition these exponents at gaps exceeding \(\lceil\log_2\sum |c_i|\rceil\). The lower part of any such gap must vanish separately by divisibility and its strict size bound. Every cluster has bounded span, so its ordered relative offsets, and the test that its coefficient sum vanishes, have finitely many effective possibilities. The remaining constraints are rational linear equalities and inequalities on the integer marks. Sorting, positivity, coincidences across the two sets and the optional adjacency requirement are all covered by a finite union of such systems.

The [rank-one cap](RankOneCap.md) applies to all parities. A successful cell cannot have two independent directions of recession: integral multiples of two rational directions, chosen in the relative interior, would give an exact two-parameter moment identity of rank at least two. A cell with an integer point and a one-dimensional recession cone lies in a bounded polytope plus one rational ray. Its lattice points are consequently a finite union of isolated points and eventual arithmetic rays, computable by rational polyhedral or Presburger elimination. Cells without integer points contribute nothing. A nonconstant ray changes an exceptional coordinate, since otherwise the unique finite ordinary support would be fixed. On an integer-parameter ray the maximum exceptional exponent eventually has positive integer slope and its count through \(X\) is a rational multiple of \(X\) plus \(O(1)\). Duplicated rays can be disjointed by their integer progressions, or by finite inclusion-exclusion. This gives the effective coefficient claimed above. Only the central order range \((n+2)/2<m<2(n+2)\) can contribute to it, by the earlier strict-strip theorem.

[Exact arithmetic verifier](verify_global_order_count.py) · [Verification record](global-order-count-check.json). The finite replay checks both sides of the uniform first-bit separation, the factorial increment identity, and the unrestricted ordinary decoder on 6,475 finite exceptional test sets. The asymptotic count follows from the proof.
