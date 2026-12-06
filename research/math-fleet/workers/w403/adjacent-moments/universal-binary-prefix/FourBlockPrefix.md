# Four blocks of binary precision for arbitrary factorial-moment supports

Let \(S,T\) be finite sets of positive exponents. A registered zero-based index \(i\) gives exponent \(i+1\). Write
\[
 W_d(U)=\sum_{I\subseteq U}d^{\overline{|I|}}\prod_{j\in I}2^j .
\]
This note gives an explicit ordinary prefix through exponent \(4R\), valid at any cutoff \(R\ge1\) below every exponent of \(T\). For narrow \(T\), the previously established W403 quadratic isometry gives an explicit single-shift binomial tail and a deterministic test on linked runs. W403 previously proved the stronger qualitative density statement simultaneously over all positive translations. The formula below supplies the next cubic moment coefficient and directly computes four blocks of precision from a finite source mask.

## A universal ordinary prefix

Suppose \(W_1(S)=W_3(T)\), write \(M=2^R\), and let \(A=\sum_{t\in T}2^{t-R}\). For a nonnegative integer \(a\) let \(\operatorname{bits}(a)\) be its occupied binary positions. Write \(e_j(a)\) for the elementary symmetric polynomial of degree \(j\) in the weights \(2^i\) at these positions. Put
\[
 \begin{split}
 u&=(3A)\bmod 4M,\\
 G&=(3A-u)/M+12e_2(A)-2e_2(u),\\
 H&=60e_3(A)-6e_3(u),\\
 Y&=(G+M(H-2uG))\bmod 2M^2 .
 \end{split}
\]
Remainders for signed quantities are least nonnegative residues. Then
\[
 S\cap[0,4R+1)=
 \bigl(R+\operatorname{bits}(u)\bigr)\ \cup\
 \bigl(2R+\operatorname{bits}(Y)\bigr). \tag{1}
\]
The two sets are disjoint.

To see uniqueness, insertion of a mark \(2^j\) increases \(W_1\) by \(2^jW_2\) of the earlier marks. This multiplier is odd. Thus a residue modulo \(2^b\) uniquely determines all ordinary marks below \(b\), by scanning upward. Since \(W_3(T)=1\bmod M\), the ordinary marks begin at or above \(R\).

Modulo \(4M^2\), \(W_3(T)\equiv1+3MA\). For ordinary normalized dyadic weights the degree-two contribution \(2M^2e_2\) is divisible by \(4M^2\), since distinct powers of two have at most one odd element. The higher terms are divisible by \(4M^2\) as \(M\) is even. Therefore \(P=R+\operatorname{bits}(u)\) is the whole ordinary prefix below \(2R+2\).

The exact difference has expansion
\[
 W_3(T)-W_1(P)\equiv M^2 G+M^3H\pmod{2M^4}.
\]
Indeed the linear discrepancy is \(M(3A-u)\), and both fourth rising coefficients and all their successors are even. Also \(G\) is divisible by four. Every term of its first summand \((3A-u)/M\) is a multiple of four, and \(2e_2(u)\) is likewise a multiple of four. Consequently \(Y\) is a multiple of four, since \(H\) is even and \(M\) is even. Inserting the marks with total weight \(M^2Y\) adds \(M^2Y W_2(P)\bmod 2M^4\), since all pair terms have the even ordinary second coefficient. Modulo \(2M^2\),
\[
 W_2(P)\equiv1+2Mu,\qquad (1+2Mu)^{-1}\equiv1-2Mu .
\]
The formula for \(Y\) follows. The proposed union has the required moment residue modulo \(2^{4R+1}\), proving (1).

## Applying the earlier quadratic isometry

Now assume \(\min T=R\) and \(\max T<2R\), so \(A\) is odd and \(0<A<2^R\). Here \(u=3A\). With \(\sigma(a)=\sum_{j\in\operatorname{bits}(a)}4^j\), the second block through exponent \(3R\) is determined by
\[
 D(A)=12e_2(A)-2e_2(3A)=\sigma(3A)-6\sigma(A)-3A^2 .
\]
Indeed (1) has \(Y\equiv D(A)\bmod 2M\). Thus the additional forced exponents in this shorter block are \(2R+2+\operatorname{bits}(D(A)/4\bmod 2^{R-1})\).

The W403 quadratic-isometry theorem, previously kernel-checked in QuadraticIsometry.lean, states that for every pair of distinct odd nonnegative masks \(A,B\),
\[
 v_2(D(A)-D(B))=1+v_2(A-B). \tag{2}
\]
If \(k=v_2(A-B)\ge2\), agreement of the low \(k\) input bits gives \(\sigma(A)\equiv\sigma(B)\bmod 4^k\), and the same applies after multiplication by three. The remaining difference is \(-3(A-B)(A+B)\), with valuation \(k+1<2k\), since \(A\equiv B\bmod4\) and both are odd. For \(k=1\), the bit at position one of \(3A\) differs from that of \(3B\). Their square-digit difference is \(4\bmod8\), while six times the other square-digit difference and the odd-square difference vanish modulo eight. This proves (2).

Consequently the map from odd residues \(A\bmod 2^R\) to
\[
 A\longmapsto D(A)/4\bmod 2^{R-1}
\]
is a bijection. Formula (2) gives well-definedness and injectivity, and the two finite sets have the same size. The exact integer root \(D(7)=0\) is unique among odd nonnegative integers. If \(R\ge3\) and \(A\ne7\), then \(v_2(A-7)<R\), so the next ordinary exponent after the linear prefix is exactly
\[
 2R+1+v_2(A-7).
\]
The exceptional mask \(A=7\) gives the already kernel-checked three consecutive exponents.

## An exponential bound for all narrow masks

Fix \(R\ge1\). The population here consists of all \(2^{R-1}\) odd masks \(0<A<2^R\); no shape, parity, width within the window, or adjacency filter is imposed. Let
\[
 B=R-1,\quad l=\lceil(R+1)/3\rceil,\quad n=|\operatorname{bits}(A)|,\quad
 p=|\operatorname{bits}(3A)|,\quad q=|\operatorname{bits}(D(A)/4\bmod 2^B)|.
\]
A collision with any finite \(S\) requires at least one of
\[
 n>R-l,\qquad p<1+l,\qquad q<l. \tag{3}
\]
Indeed, otherwise there are at least \(1+2l\ge n+2\) forced ordinary marks. From \(p\) distinct exponents starting at or above \(R\), and \(q\) distinct additional exponents starting at or above \(2R\), their exponent sum is at least \(R(1+3l)+l^2\). The exponent sum on \(T\) is at most
\[
 2R(R-l)-(R-l)(R-l+1)/2
\]
by taking the largest \(R-l\) distinct exponents below \(2R\). Twice the lower bound minus twice the upper bound is \(3R-3R^2+8Rl+3l^2-l\); it is increasing for \(l\ge0\) and already equals \(6R\) at \(l=(R+1)/3\).

Using those forced marks in one ordinary summand gives \(W_1(S)\ge(n+2)!\,2^{\sum T}\). On the exceptional side the leading term is \((n+2)!\,2^{\sum T}/2\). Including all summands multiplies it by less than \(M/(M-1)\le2\). To check the latter bound, the ratio of all terms deleting \(j\) marks to the leading term is at most
\[
 \binom nj\frac{(n-j+2)!}{(n+2)!} M^{-j}\le M^{-j}/j! .
\]
Summing the finite series gives the strict bound. This rules out equality.

The input \(A\) is odd, hence \(n-1\) has binomial counts \(\binom Bj\). Multiplication by three permutes odd residues modulo \(2^R\), so \(p\) is at least the population of a mask whose population minus one has the same counts. Finally \(q\) has exactly these binomial counts by the permutation proved in (2). The union bound in (3) therefore leaves at most
\[
 3\sum_{j=0}^{l-1}\binom{R-1}{j} \tag{4}
\]
possible masks. No pairwise independence is used. One elementary asymptotic bound follows by using \(2^{-j}\ge2^{-(l-1)}\) for \(j\le l-1\) in the binomial theorem. Thus the sum in (4) is at most \(2^{l-1}(3/2)^{R-1}\); divided by \(2^{R-1}\), its exponential base is \(2^{1/3}(3/4)<1\). The result gives a density-zero necessary set. It does not decide every surviving mask.

## Linked runs in the registered odd-cardinality case

Suppose every maximal run in \(T\) has length at least two. Let \(d\) count the gaps containing exactly one missing exponent and let \(n=|T|\). An \(a\)-run starting at \(t\) contributes the exponents
\[
 \{t\}\cup[t+2,t+a-1]\cup\{t+a+1\}
\]
to the binary expression for three times its linear sum. There are \(a\) positions and their sum exceeds the input exponent sum by \(a\). At each one-hole boundary the next run starts at \(U=t+a+1\). The two \(U\)-bits merge into a single \(U+1\)-bit. This location was absent because the next run has length at least two. Consecutive boundaries in a chain are at least three positions apart, so all these carry operations are independent even when two boundaries touch the same run.

Let \(P=R+\operatorname{bits}(3A)\). The resulting linear prefix satisfies
\[
 |P|=n-d,\qquad \sum P-\sum T=n+\sum_{\rm boundaries}(1-U).
\]
If \(|S|\ge n\), at least \(d\) further exponents are at or above \(2R+2\), giving an exponent gain at least \(n\). In the registered case with odd \(n\ge5\), \(M\ge2^n\), and \(2^n(M-1)/M\ge2^n-1\ge(n+1)(n+2)/2\). The last inequality follows at \(n=5\) and then grows by induction. The ordinary leading bound again exceeds the exceptional upper bound. For \(n=3\) an all-long-run support is the previously settled consecutive triple.

Hence an odd-cardinality collision must have \(|S|\le n-2\). For \(A\ne7\), (2) forces \(|S|>n-d\), so no such collision exists if \(d\le2\). This covers two one-hole gaps that share a middle long run and places no upper bound on \(n\). For general \(d\), (1) gives at least \(q\) additional marks, and \(q\le d-2\) is necessary.

## Replay and credits

Run `node verify_prefix_words.js` for exact arbitrary-precision checks of the four-block formula, the isometry, the linked-run count and the finite density implications. As a separate finite experiment take \(R\) equal to the bit length of \(A\), with \(R\le17\), \(n\) odd and a neighboring pair in the input. Using just the prefix in (1), its least extra mark when needed for odd cardinality, and the full-subset leading bound leaves only \(A=7\), whose separate prior kernel exclusion is available below. This finite experiment does not establish the unrestricted theorem.

The registered adjacent-support formulation is due to @kamijyojapan. The weighted-subset representation is due to @RoaringRagnar. The all-three-against-three theorem is due to @jknollm, and @YizhiJiao proved an initial-adjacent triple range. The earlier mask-distribution packet proved the quadratic coefficient and its exact valuation for all odd inputs, and its later all-translations theorem already gives exponential decay without fixing the shift. The present computations give the explicit cubic coefficient through exponent \(4R\), the finite binomial bound (4), and the linked-two-boundary deduction. It has a mathematical proof and an exact executable replay. The registered H1 remains open.

- [Registered ancestor](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
- [Previous cardinality packet](https://github.com/tharunekam/math-work/tree/70559eaa60558bd20bff833d95eef9773bfcecfc/research/math-fleet/workers/w403/adjacent-moments/prefix-cardinality)
- [Previously checked consecutive triple](https://github.com/tharunekam/math-work/actions/runs/47581544441)

- [Earlier W403 decoder and quadratic isometry](https://github.com/tharunekam/math-work/blob/263b8d98bfd68d486dcb973565675e941d51b4e7/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/MaskDistribution.md)
- [Earlier kernel-checked quadratic valuation law](https://github.com/tharunekam/math-work/blob/b9e994d6138ee56530f138eaf16cb6df3c793b89/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/QuadraticIsometry.lean)
- [Earlier W403 density theorem simultaneous in all translations](https://github.com/tharunekam/math-work/blob/ca9962d8435fd44e5f20ad82b70f2388ca8a3700/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/AllTranslations.md)
