# A quadratic lower bound for adjacent exceptional triples

## Statement and scope

For a finite set \(P\) of positive weight exponents, define

\[
 Q_d(P)=\sum_{I\subseteq P} d^{\overline{|I|}}\,
             2^{\sum_{e\in I}e}.
\]

Thus \(Q_1\) is the ordinary factorial moment and \(Q_3\) is the exceptional moment in the registered problem. An exponent \(e\) here corresponds to the canonical support index \(e-1\).

Let \(R\ge11\), \(h\ge5R+8\), and let \(S\) be any finite set of positive exponents with odd cardinality. If

\[
 Q_1(S)=Q_3(\{R,R+1,h\}),
\]

then

\[
 \boxed{\quad
 h\ge9R^2+2R-37+
      \left\lfloor\log_2((2R+1)!)\right\rfloor .
 \quad}
\]

There is no upper bound on the cardinality or exponents of \(S\). For \(R=11\), the necessary lower bound on \(h\) is \(1148\).

The first high-word argument below also applies to ordinary supports of either parity and all \(R\ge4\). It proves

\[
 h\ge\frac{7R^2+9R-2}{2}
       +\left\lfloor\log_2((R+2)!)\right\rfloor-2R-6.
\]

The supplied core Lean drafts implement this first bound, including the initial forced prefix and positivity argument. Their kernel replay is pending. The longer word, parity improvement, and final boxed bound have a written proof, independent peer review, and exact arithmetic verification. The full registered H1 remains open.

## Prior result and attribution

The canonical theorem \(\mathrm{Triples.tripleRange}\), authored by @YizhiJiao and merged in PR141573, already excludes equality for every ordinary support when

\[
 R+2\le h\le5R+7.
\]

Consequently the boxed necessary bound, together with that earlier theorem, applies to every possible collision with \(R\ge11\) and \(h\ge R+2\). The independent \(1101\) calculation developed during W403 lies inside that previously proved range. This packet advances the range above the earlier linear cutoff. The registered adjacent-support target is due to @kamijyojapan, and the factorial subset representation follows @RoaringRagnar's predecessor work. [Canonical prior theorem at its immutable merge](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean)

## The next exponent is forced

For a fixed ordinary prefix \(P\), write \(q_d=Q_d(P)\). Inserting a new weight \(2^e\) changes the row by

\[
 q_d\longmapsto q_d+d\,2^e q_{d+1}.
\]

Every \(q_2\) is odd, since its constant term is \(1\) and every other term contains an even weight. If \(e\) is the smallest exponent of the remaining ordinary support, all contributions beyond its first insertion are divisible by \(2^{e+1}\). Therefore

\[
 v_2(Q_1(S)-q_1)=e.
\]

The previously kernel-checked \(\mathrm{exact\_next\_weight}\) lemma records this fact for arbitrary finite completions. Positivity also gives \(q_1\le Q_1(S)\) for each forced prefix.

Put

\[
 M=2^R,\qquad
 A=1+9M+24M^2,\qquad
 B=3+36M+120M^2,\qquad N=A+B2^h .
\]

Expanding the exceptional triple gives \(Q_3(\{R,R+1,h\})=N\).

Assume \(R\ge1\) and \(h\ge5R+8\). Successive residuals force the ordinary weights

\[
 M,\qquad8M,\qquad8M^2,
\]

at exponents \(R,R+3,2R+3\). Indeed the residuals before these insertions are

\[
\begin{aligned}
 N-1
   &=M\bigl(9+24M+B2^{h-R}\bigr),\\
 N-(1+M)
   &=8M\bigl(1+3M+B2^{h-R-3}\bigr),\\
 N-(1+9M+16M^2)
   &=8M^2\bigl(1+B2^{h-2R-3}\bigr).
\end{aligned}
\]

Each parenthesized factor is odd. Thus these are the first three ordinary exponents and there are no intervening marks.

Call this prefix \(P\). Direct expansion gives

\[
\begin{aligned}
 q_1&=1+9M+24M^2+144M^3+384M^4,\\
 q_2&=1+18M+64M^2+432M^3+1536M^4.
\end{aligned}
\]

With \(K=3R+4\),

\[
 q_1=A+2^K(9+24M),\qquad q_2\equiv1\pmod M.
\]

The residual \(N-q_1\) is divisible by \(2^K\). Its nonnegativity follows from the assumed completion. The next-exponent argument therefore excludes every new mark below \(K\).

## A block of \(R\) high bits

Expose all ordinary exponents from \(K\) through \(K+R-1\), and encode them by

\[
 m=\sum_{\substack{e\in S\\K\le e<K+R}}2^{e-K},
 \qquad 0\le m<2^R .
\]

Terms containing two high weights are divisible by \(2^{2K}\). Since \(K\ge R\), their contribution vanishes modulo \(2^{K+R}\). The later ordinary tail also vanishes modulo this power. Since \(h\ge K+R\),

\[
 9+24M+m q_2\equiv0\pmod M.
\]

For \(R\ge4\) this determines

\[
 m=M-9.
\]

The \(R\)-bit word for \(M-9\) contains every position except offset \(3\). It has \(R-1\) marks. Together with the initial three marks, the forced set has \(R+2\) elements and exponent sum

\[
 E=\frac{7R^2+9R-2}{2}.
\]

All terms in the ordinary moment are nonnegative. Taking the full subset of these forced marks yields

\[
 (R+2)!\,2^E\le N.
\]

For \(M\ge16\),

\[
 A<32M^2\le2^h,\qquad B+1\le128M^2,
\]

and hence

\[
 N<2^{h+2R+7}.
\]

Combining the last two inequalities proves the first stated bound. In particular, already with the factorial replaced by \(1\),

\[
 7R^2+5R\le2h+14.
\]

For \(R\ge4\), this implies \(h\ge2K\). Thus the next longer-word argument follows from the assumed collision.

For \(R=1,2,3\), the same congruence gives the all-one \(R\)-bit word. The forced counts are \(4,5,6\), and the exponent sums are \(17,35,60\). Using the exact affine coefficients \(A,B\) gives necessary bounds \(h\ge13,31,57\). Odd cardinality of \(S\) adds a mark at exponent at least \(K+R\) when the forced count is even. The resulting bounds are \(h\ge23,31,76\). These also imply \(h\ge2K\).

## The complete \(K\)-bit block

Now expose all ordinary exponents from \(K\) through \(2K-1\), with mask \(m\) satisfying \(0\le m<2^K\). Since \(h\ge2K\), the same linearization gives

\[
 (9+24M)+m q_2\equiv0\pmod{2^K}.
\]

The second row is odd, so the mask is unique.

Define the integer polynomial

\[
 D(M)=8M^3-1908M^2+138M-9.
\]

The following exact identity proves its residue for every integer \(M\),

\[
\begin{aligned}
 &(1+18M+64M^2+432M^3+1536M^4)D(M)+(9+24M)\\
 &\qquad=16M^3\bigl(
 -1837-4761M-38236M^2-182952M^3+768M^4
 \bigr).
\end{aligned}
\]

Thus the full mask is the residue of \(D(M)\) modulo \(2^K=16M^3\).

For \(R\ge11\), the mask has base-\(M\) digits

\[
 [\,M-9,\ 137,\ M-1908,\ 7\,].
\]

All digits are nonnegative and fit their blocks. The last digit occupies four available bits. The three sparse constants have

\[
\begin{array}{c|c|c}
 \text{constant} & \text{set bit positions} & \text{sum of positions}\\ \hline
 137 & 0,3,7 & 10\\
 1907 & 0,1,4,5,6,8,9,10 & 43\\
 7 & 0,1,2 & 3
\end{array}
\]

The digit \(M-1908=(M-1)-1907\) is the complement of the eight listed bits of \(1907\) within its \(R\)-bit block. Therefore the four high blocks contain

\[
 (R-1)+3+(R-8)+3=2R-3
\]

marks. Adding the original three produces exactly \(2R\) forced marks.

Their total exponent sum is

\[
 E_2=9R^2-2R-39.
\]

For completeness, the high-word contribution is

\[
 (2R-3)K+3R^2-5R-33,
\]

and the original three contribute \(4R+6\).

The original support \(S\) has odd cardinality. It must therefore contain another mark. All positions below \(2K\) have already been fixed by the word, so this extra exponent is at least \(2K=6R+8\). A forced ordinary subset now has \(2R+1\) marks with exponent sum at least

\[
 E_{\rm odd}=9R^2+4R-31.
\]

Its full monomial gives

\[
 (2R+1)!\,2^{E_{\rm odd}}\le N<2^{h+2R+7}.
\]

Taking the integer power-of-two bounds yields the boxed theorem.

The same full-mask formula gives the following exact bounds for the finitely many smaller values. Here the exponent sums include the additional mark when odd cardinality requires it. Each row follows by inspecting the exact mask and comparing its factorial monomial with \(A+B2^h\).

| \(R\) | Forced marks after parity | Exponent-sum lower bound | Necessary \(h\) |
|---:|---:|---:|---:|
| 1 | 9 | 71 | 81 |
| 2 | 11 | 127 | 142 |
| 3 | 11 | 170 | 183 |
| 4 | 11 | 202 | 213 |
| 5 | 13 | 304 | 320 |
| 6 | 15 | 403 | 425 |
| 7 | 17 | 536 | 564 |
| 8 | 17 | 577 | 603 |
| 9 | 19 | 734 | 766 |
| 10 | 21 | 909 | 948 |

## Intermediate longer block

The first extension can also be seen before the full block. Modulo \(16M^2\), the forced mask of length \(2R+4\) is

\[
 12M^2+138M-9.
\]

For \(R\ge8\), its base-\(M\) digits are \([M-9,137,12]\). The total forced count is \(R+7\), and its exponent sum is \(E+22R+35\). The exact verifier retains this congruence as an independent check on the full expansion.

## Reproduction and verification

Run the standalone verifier with

\[
 \texttt{node verify\_adjacent\_high\_word.js}.
\]

It reconstructs both moments from the subset insertion rule using sparse integer polynomials. It verifies the polynomial row identities, both high-mask congruences, and the positivity inequalities. It independently decodes 256 initial words for \(1\le R\le64\) at four high-exponent offsets. It also decodes all 64 complete \(K\)-bit words, verifies their exact forced supports and factorial monomials, and checks the displayed numerical thresholds.

Every numerical operation uses exact integers. The finite replays support the symbolic proof and record their explicit ranges. The three Lean files are candidates for a kernel replay of the first universal high-word bound. Their imports refer to W403 core helper modules previously checked on Lean4.33.1 in run47581544441. The source hashes and the exact verifier result are recorded in the manifest and receipt.
