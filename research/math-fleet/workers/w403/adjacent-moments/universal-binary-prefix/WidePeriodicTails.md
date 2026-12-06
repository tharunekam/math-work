# An adjacent support with an arbitrary wide tail

Let \(m\ge2048\) and \(R\ge7m\). The exceptional support consists of the \(5m\) exponents
\[
 T_0=\{R+7j+i:0\le j<m,\ i\in\{0,1,3,4,5\}\}
\]
together with any finite set \(H\) of additional exponents \(h\ge R+7m\). Put \(k=|H|\). If
\[
 \sum_{h\in H}(h+1)+18kR\ \le\ (m-18)R, \tag{1}
\]
then \(W_3(T_0\cup H)\ne W_1(S)\) for **every** finite ordinary support \(S\). No parity condition is needed for this theorem. It applies to the registered task whenever the required cardinalities are odd.

For example, all tail subsets of \([R+7m,4R]\) with \(23k\le m-18\) obey (1). Thus a linear number of freely located marks can extend the exceptional support beyond the narrow window and can start immediately after the final period. The weighted condition also allows a single exponent as large as \((m-36)R-1\), by taking \(k=1\); one can take even \(m\) for odd total exceptional cardinality. The source has adjacent marks in every repeated block. [Registered problem, with credit to @kamijyojapan](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)

## A finite carry inequality

For an integer \(x\in[0,2^w)\), suppose each run of ones in its \(w\)-bit representation has length at most \(L\). Then for every nonnegative \(y\),
\[
 \operatorname{pc}((x+y)\bmod 2^w)
 \ \ge\ \operatorname{pc}(x)-L\operatorname{pc}(y\bmod 2^w). \tag{2}
\]
Truncate \(y\) to \(w\) bits and add with incoming carry zero. Every maximal consecutive interval of outgoing carries starts at a bit where \(x_i=y_i=1\). Every zero of \(x\) inside the interval requires \(y_i=1\), at a different position from its start. If the interval contains \(s\) such zeros, its length is at most \(s+L(s+1)\), which is at most \((L+1)\) times its number of occupied \(y\)-bits, minus one. Consequently the total number of outgoing carries is at most \((L+1)\operatorname{pc}(y)\) minus the number of carry intervals. Summing the bit-addition equations shows that the loss of population relative to \(\operatorname{pc}(x)+\operatorname{pc}(y)\) is this number of outgoing carries **plus the final carry**. A final carry implies at least one interval, which absorbs this correction. This covers carries starting at the first bit, ending at the last bit, and wrapping out of the word. With no carries the inequality holds directly.

## The ordinary prefix in the presence of all tail marks

Write \(U=2^{7m}\), \(M=2^R\), and \(A=59(U-1)/127\) for the normalized core mask. For \(D(a)=\sigma(3a)-6\sigma(a)-3a^2\), with \(\sigma(a)=\sum_{i\in\operatorname{bits}(a)}4^i\), the preceding mixed-period identity gives
\[
 D(A)\equiv\delta=-2241400/693547\pmod U .
\]
Let \(x=\delta\bmod U\) and \(z_m=\operatorname{pc}(x)\). The base-128 digit recurrence from the earlier proof has, after its first six digits, a 254-digit repeating segment with 886 ones. Its longest run of ones is nine, including the junction from the initial digits and the junction between successive periods. The fixture checks the transient and two full periods exactly; the periodic word contains a zero. Therefore every truncation \(x\) has the same upper bound nine on its one-runs. Moreover
\[
 \lambda_m=1-2m+z_m
 \ge 1-2m+886\left\lfloor\frac{m-6}{254}\right\rfloor \ge m
 \quad(m\ge2048).
\]
For the last inequality, replace the floor by \((m-259)/254\), check \(m=2048\), and observe that the difference increases by \(124/254\) at each step. [Mixed-period proof and exact cycle counts](https://github.com/tharunekam/math-work/blob/945ff4b5a8013a4dce04b69d538a4a60f7098368/research/math-fleet/workers/w403/adjacent-moments/universal-binary-prefix/MixedPeriodicSupports.md)

Split \(H\) at \(2R\). The marks \(h<2R\) give a new normalized mask \(A'=A+\sum_{h<2R}2^{h-R}<M\), with \(A'\equiv A\bmod U\). The quadratic coefficients also agree modulo \(U\), as each individual term of \(D\) depends only on those low input bits. Put \(e=\lfloor3A'/M\rfloor\in\{0,1,2\}\), \(Z=\sum_{h\ge2R}2^{h-2R}\), and
\[
 Y=(x+e+3Z)\bmod U .
\]
Any equality of moments forces all the ordinary exponents in the two disjoint sets
\[
 R+\operatorname{bits}(3A\bmod U),\qquad
 2R+\operatorname{bits}(Y). \tag{3}
\]

Indeed for the near exceptional mask \(A'\) alone the known quadratic decoder gives the ordinary prefix \(R+\operatorname{bits}(3A')\) and the further bits of \(D(A')\) starting at \(2R\). In positions \(2R,\ldots,2R+7m-1\) this is the word \(e+D(A')\bmod U\), since \(D(A')\) is divisible by four. Below \(R+7m\) the near perturbation leaves the linear bits of \(3A\) unchanged. Now work modulo \(2^{2R+7m}\), which divides \(2^{3R}\). Adding the far exceptional marks changes this moment by \(3\cdot 2^{2R}Z\): every other term involving one of these marks contains a second factor with exponent at least \(R\). For the ordinary prefix below \(2R\), adding a word \(V\) starting at \(2R\) changes its moment by \(2^{2R}V\) modulo the same modulus. Products involving a second weight again vanish. Ordinary low bits are uniquely determined since adding a mark at exponent \(i\) changes the moment by \(2^i\) times an odd integer. This proves (3), including arbitrary marks in the region immediately above \(2R\). [Quadratic decoder and prefix conventions](https://github.com/tharunekam/math-work/blob/da6f411b31bf5169aaf77989af7422f4cfb3d3ed/research/math-fleet/workers/w403/adjacent-moments/universal-binary-prefix/FourBlockPrefix.md)

Binary addition and truncation cannot increase population above the sum of the operand populations. Hence \(\operatorname{pc}((e+3Z)\bmod U)\le1+2k\). Inequality (2) gives \(z=\operatorname{pc}(Y)\ge z_m-9(1+2k)\). The linear set in (3) has \(3m\) elements: the first base-128 digit is 49, and every later one below \(U\) is 50, each of population three. The surplus of forced ordinary marks over the core population \(5m\) is therefore
\[
 \lambda'=z-2m\ge\lambda_m-10-18k\ge m-10-18k. \tag{4}
\]
Condition (1) and \(h+1\ge R\) imply \(19k\le m-18\). In particular \(\lambda'\ge k\).

## Exponent sum and moment comparison

Put \(j_0=7(m-1)/2\). The sum of the unshifted linear ordinary positions in (3) is at least \(3m j_0\). The sum of the unshifted core positions is at most \(5m j_0+6(5m)\). Each of the \(z\) further forced exponents is at least \(2R\). If \(P\) denotes the union in (3), then
\[
 \begin{split}
 \sum P-\sum T_0
 &\ge (\lambda'+z)R-2m j_0-6(5m)\\
 &=\lambda'(R+j_0)+z(R-j_0)-6(5m)\\
 &\ge(\lambda'-6)R\ge(m-16-18k)R .
 \end{split}
\]
Here \(5m\le R\), \(j_0\le R\), and (4) is nonnegative. Subtracting \(\sum H\) via (1) leaves at least \(2R+k\), greater than or equal to \(n=5m+k\). Also \(|P|\ge n\).

The full-subset term on \(P\) makes the ordinary moment at least \(n!\,2^{\sum(T_0\cup H)+n}\). The exceptional moment is strictly less than \((n+2)!\,2^{\sum(T_0\cup H)}M/(2(M-1))\), using the usual factorial leading estimate and the minimum exponent \(R\), regardless of the largest exponent. For \(M\ge4\) and \(n\ge5\), \(2^n(M-1)/M\ge3\cdot2^{n-2}\ge(n+1)(n+2)/2\). This proves strict separation. [Leading estimate](https://github.com/tharunekam/math-work/blob/db762ecdf9c2fe0819f2ff222b0ad4120cb874b5/research/math-fleet/workers/w403/adjacent-moments/leading-term/LeadingMoment.md)

Run `node verify_wide_periodic_tails.js` for the carry boundary tests, complete rational-word period, and independent direct moment residue checks of (3) with both near and far tails. The mathematical proof allows arbitrary \(m,R,H\) under its hypotheses. The program's sample checks of (3) supplement that proof. The registered H1 remains open.

The companion TruncatedCarry.lean states and proves the finite-column population inequality by induction with an arbitrary incoming carry. Its Lean kernel replay is pending.
