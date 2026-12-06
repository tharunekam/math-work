# A dyadic-label code with expansion \((\log a)^{1+o(1)}\)

There is an explicit injection \(E:\mathbb N\to\mathbb N\) for which \(E(a)+E(b)\) determines \(a+b\) and the unordered pair of dyadic labels. Set \(j(a)=\lfloor\log_2 a\rfloor\) for \(a\ge1\), and \(j(0)=0\). On \([2^j,2^{j+1})\) the code satisfies

\[
1\le E(a)<16\,2^j(j+1)\,2^{5\sqrt{\log_2(j+1)}} .
\]

The qualitative coding hypothesis R2.H2 already has a canonical Lean proof. Its construction uses triangular source chunks and records parts of the label and its square. The code below gives a smaller expansion bound. The proof is on paper with an executable finite check. [Canonical R2.H2 proof, blob 755c7243](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/proofs/Erdos39.erdos_39.R2.H2.lean)

## One signed label suffices

Put \(f(i)=(-1)^i i\). The data \(S=a+b\) and \(f(j(a))+f(j(b))\) determine the unordered labels. For \(S=0\) both inputs and labels are zero. Otherwise put \(t=\lfloor\log_2S\rfloor\). The larger label \(r\) belongs to \(\{t-1,t\}\cap\mathbb N\), since \(2^r\le S<2^{r+2}\).

For a fixed possible \(r\), subtract \(f(r)\) from the tag sum and use the injectivity of \(f\) to identify the smaller label. To distinguish \(r\) from \(r-1\), observe that \(f(r)\) is a new extreme among \(f(0),\ldots,f(r)\). The jump \(|f(r)-f(r-1)|=2r-1\) exceeds the diameter of \(\{f(0),\ldots,f(r-1)\}\), which is \(2r-3\) for \(r\ge2\) and zero for \(r=1\). An equality \(f(r)+f(m)=f(r-1)+f(n)\) with \(m,n\le r-1\) contradicts that diameter bound. If \(m=r\), then \(2f(r)\) lies strictly outside the range of sums of two previous tags. These cases prove uniqueness.

## Integer digits and decoding

Fix increasing integers \(0=e_0<e_1<\cdots\). Define

\[
\ell_k=e_{k+1}-e_k,\quad F_k=2^{\ell_k},\quad
s_k=2^{e_k}-1,\quad w_k=s_{k+1}-s_k,\quad
b_k=s_k+e_k+3k.
\]

The input bits from \(s_k\) to \(s_{k+1}-1\) form the integer \(c_k(a)=\lfloor a/2^{s_k}\rfloor\bmod 2^{w_k}\). The label bits from \(e_k\) to \(e_{k+1}-1\), with their common sign, give

\[
v_k(a)=(-1)^{j(a)}
\left(\left\lfloor j(a)/2^{e_k}\right\rfloor\bmod F_k\right).
\]

Take \(C_k=4F_k\), \(D_k(a)=C_kc_k(a)+v_k(a)\), and \(E(a)=\sum_{k\ge0}D_k(a)2^{b_k}\). For \(a=0\) all digits vanish. For \(a>0\), let \(K\) be the largest index with \(s_K\le j(a)\). All terms above \(K\) vanish, since a nonzero tag requires \(2^{e_k}\le j(a)\). The highest source chunk contains the leading bit of \(a\), so \(D_K(a)\ge C_K-(F_K-1)\ge1\).

Adjacent positions give the radix \(M_k=2^{b_{k+1}-b_k}=2 C_k\,2^{w_k}\). Each lower digit is at least \(-(M_k-1)\); summing these lower bounds with place weights telescopes to \(-(2^{b_K}-1)\). Thus \(E(a)\ge1\). The same argument shows that a suffix with a nonzero source chunk has positive value.

Write \(Y_k=D_k(a)+D_k(b)\). This digit belongs to the integer interval

\[
[-2(F_k-1),\,2C_k(2^{w_k}-1)+2(F_k-1)].
\]

Its width is \(M_k-2C_k+4(F_k-1)<M_k\). From the code sum, reduction modulo \(M_0\) identifies \(Y_0\) uniquely in this interval. Subtract \(Y_0\), divide by \(M_0\), and repeat to identify each subsequent digit. This works for signed digits because uniqueness uses interval width and congruence. Every valid sum has finite support. A zero suffix has all remaining pair digits zero by the same congruence argument.

Within \(Y_k\), its residue modulo \(C_k\) gives the unique signed sum \(v_k(a)+v_k(b)\in[-2(F_k-1),2(F_k-1)]\). Subtract that value and divide by \(C_k\) to obtain \(c_k(a)+c_k(b)\). Recombining the source sums with weights \(2^{s_k}\) gives \(a+b\). Recombining the signed sums with weights \(2^{e_k}\) gives \(f(j(a))+f(j(b))\). The label lemma finishes decoding. If \(E(a)=E(b)\), comparing the pair sums for \((a,a)\) and \((b,b)\) gives \(2a=2b\), proving injectivity.

## Expansion

For input \(a\) with label \(j\), replacing all tag digits by their absolute values gives an upper bound. Tag bits and raw bits occupy disjoint positions, also across distinct chunks. A source bit at position \(r\in[s_k,s_{k+1})\) lands at position \(r+e_{k+1}+3k+2\). A used tag bit lies below the corresponding raw chunk and has \(s_k\le j\). Consequently all bits of the upper bound have position at most \(j+e_{K+1}+3K+2\), giving

\[
E(a)<2^j\,2^{e_{K+1}+3K+3}.
\]

For any fixed integer \(d\ge1\), choosing \(e_k=dk\) gives \(2^{dK}\le j+1\) and expansion factor at most \(2^{d+3}(j+1)^{1+3/d}\). In particular \(d=1\) gives the polynomial bound \(16(j+1)^4\).

For one code valid at the limiting exponent, choose \(e_k=k^2\). Then \(K=\lfloor\sqrt{\log_2(j+1)}\rfloor\) and the exact integer factor \(h(j)=2^{K^2+5K+4}\) is nondecreasing with

\[
h(j)\le16(j+1)2^{5\sqrt{\log_2(j+1)}}.
\]

In particular \(h(j)=j^{1+o(1)}\) as \(j\to\infty\), and for every fixed natural \(r\ge1\), \(h(j)^r\le2^j\) eventually. This verifies the size and subexponential requirements of the existing coding premise.

## A lower bound for any such code

Consider any encoder satisfying the same pair-decoding rule, with \(1\le E(a)\le 2^j H(j)\) on dyadic block \(j\). Take \(H\) nondecreasing, passing to its running maximum when needed. For integers \(J\ge1\) and \(1\le s\le J\), let \(X=2^J\). Pair each of the \(X\) integers \(a\in[X,2X)\) with each representative \(2^r\) for \(0\le r\le J-s\). All \(X(J-s+1)\) code sums are distinct: their decoded unordered labels \(\{J,r\}\) identify \(r\), and the ordinary sum then identifies \(a\). Each positive integer code sum is at most \((X+2^{J-s})H(J)\). Consequently

\[
H(J)\ge\frac{J-s+1}{1+2^{-s}}.
\]

Choosing \(s=\lceil\log_2J\rceil\) for \(J\ge2\) gives \(H(J)\ge J-O(\log J)\). Thus the exponent one in the square schedule's \(j^{1+o(1)}\) expansion bound is optimal for uniform encoders that recover both ordinary sums and dyadic labels. This counting statement allows an encoder specialized to a smaller input family to behave differently.

## Consequence of the open block hypothesis

Assume the registered child supplies a single family of Sidon blocks \(B_j\subset[2^j,2^{j+1})\), with mutually disjoint sets of positive differences and \(|B_j|\ge2^{j/2}/(j+2)^2\). Form \(A=\bigcup_j E(B_j)\) using the square schedule above. Equal sums in \(A\) give equal sums of original points with the same unordered block labels. If all four points belong to one block, Sidonicity gives the result. Otherwise reorder each pair according to its two distinct labels. An equality \(a+b=u+v\) with \(a,u\) in one block and \(b,v\) in the other either matches both entries or yields the same positive difference in the two blocks. The latter is excluded. Hence \(A\) is Sidon.

Let \(N\ge16\) and take the largest \(j\) with \(2^j h(j)\le N\). Such a \(j\) exists since \(h(0)=16\). Its block contributes at least \(|B_j|\) distinct positive integers to \(A\cap[1,N]\), and \(N<2^{j+1}h(j+1)\). Thus

\[
|A\cap[1,N]|>
\frac{\sqrt N}{(j+2)^2\sqrt{2h(j+1)}}\ge
\frac{\sqrt N}{\sqrt{32}\,(\log_2N+2)^{5/2}
\,2^{(5/2)\sqrt{\log_2(\log_2N+2)}}}.
\]

The last inequality uses \(j\le\log_2 N\) and the expansion bound at \(j+1\). This same \(A\) therefore has counting function at least \(\sqrt N/(\log N)^{5/2+o(1)}\) for all sufficiently large \(N\). The assertion depends on the full block hypothesis. Cilleruelo's unconditional exponent \(\sqrt2-1\) is smaller than the \(1/2\) required for the polynomial-loss counts. [Exact block target](https://lefttosolve.com/p/Erdos39.erdos_39.R2.H1.R1.H1) · [Cilleruelo, *Infinite Sidon sequences*](https://doi.org/10.1016/j.aim.2014.01.011)

## Finite checks

Run the accompanying polynomial_code.py with the Python standard library. For each of the fixed schedules \(d=1,2,4\) and the square schedule, the program independently decodes all 73,920 unordered pairs from \([0,383]\) and 432 additional pairs straddling binary and chunk boundaries up to source bit 65,536. It checks positivity, injectivity on the small range, recovered ordinary sums, decoded unordered labels, and the stated bit-length bound. The four fixed-range sets of code sums have sizes 8,331, 6,009, 3,795, and 5,625 respectively.
