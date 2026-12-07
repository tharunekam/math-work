# Constructive search for a quartic input with a cubic output index

The surviving target considered here is an actual polynomial identity. Write the output index as \(S(Y)=s_3Y^3+s_2Y^2+s_1Y+s_0\) with integral coefficients and \(s_3>0\). In either of the following two boxes, for each fixed polynomial \(S\), only finitely many triangular integers \(m\) have \(D(m)=T_{S(10^k)}\). In both boxes \(s_3\) is unbounded.

| Box | \(s_0\) | \(s_1\) | \(s_2\) |
| --- | --- | --- | --- |
| High terminals | 2,001 through 1,000,000 | 1 through 100,000 | 1 through 100,000 |
| Small terminals | 0 through 5 | 1 through 2,000 | 1 through 500 |

This search produced no infinite family. The original sequence may be infinite through other cubic indices or other outputs. Earlier work established the three possible constant leading-digit rays, screened five specific quartic input leading pairs, and independently reconstructed quartics with a bounded normalized linear coefficient or a bounded normalized cubic-output leading coefficient. The present reconstruction instead bounds \(s_0,s_1,s_2\) and solves for \(s_3\). These regions overlap. In the high-terminal scan 51 of the 97 surviving first-block states have \(|r_1|\) still above 100,000 after removing all integral factors of 10. The prior five secondary-leading cases have a quadratic input coefficient with a factor 11 in its reduced denominator. The integer-output block model here has only denominators 2 and 5 in its centered square root. [W125 leading rays](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/polynomial/LEADING_DIGITS.md) · [W125 secondary-leading controls](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/polynomial/secondary-leading/QUARTIC_CONTROLS.md) · [Prior fixed-leading reconstruction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/CONSTRUCTION_FRONTIER.md) · [Prior normalized-linear reconstruction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/REPAIR_FRONTIER.md)

## Why this is the remaining cubic branch

Put \(X=10^{k-1}\). If \(Q(X)=T_{S(10X)}\) has a negative coefficient the borrowed-block theorem proves finiteness. Otherwise \(s_0\ge0\), because an intermediate positive argument with \(S=-1/2\) would give \(Q=-1/8\). The degree-5 and degree-1 coefficients of \(Q\) force \(s_2,s_1\ge0\). Its degree-3 coefficient is positive. The unrestricted-input reduction gives \(R^2=A10^s X^j+B\) with \(6<j<12\), \(j\) even, \(\deg B=6\). Each interior \(B_i\) is nonzero precisely when \(Q_i\) is nonzero. If \(j=10\), vanishing coefficients at degrees 9, 8, 7 force \(R=r_5X^5+r_1X+r_0\); this square has zero cubic coefficient, contradicting \(B_3\ne0\). At \(j=8\) the missing degree 7 forces
\[
 R=r_0+r_1X+r_2X^2+r_4X^4,\qquad r_0>0,\quad r_1r_2r_4\ne0.
\]
We choose the sign of \(R\) using its constant term. Nonvanishing of \(r_1,r_2\) follows from \(B_3=2r_1r_2\). Consequently \(B_1=2r_0r_1\) and \(B_5=2r_1r_4\) are nonzero, which forces \(s_1,s_2>0\). Thus signed cubic indices and indices omitting their linear or quadratic term introduce no additional branch. [Unrestricted-input reduction](POLYNOMIAL_OUTPUT_DEGREES.md#from-an-unrestricted-input-to-the-earlier-plateau-hypotheses) · [Borrowed-block theorem](BORROWED_POLYNOMIAL_OUTPUT.md)

In increasing order the seven output blocks \(V_i=[X^i]Q\) are
\[
 \begin{split}
 &T_{s_0},\quad 5s_1(2s_0+1),\quad 50(s_1^2+s_2(2s_0+1)),\\
 &500(s_3(2s_0+1)+2s_1s_2),\quad
 5000(s_2^2+2s_1s_3),\quad100000s_2s_3,\quad500000s_3^2 .
 \end{split}
\]
All fixed blocks are separated by long runs of zero differences. The terminal block may be zero and is then represented by a single zero after padding. The degree-6 coefficient \(B_6\) of the fixed part comes from the high block and its first gap, excluding the term \(A10^hX^6\) for the initial digit run.

## Exact lower-chain reconstruction

On a nonterminal block emitted by digits \(x_0,\ldots,x_L\), let \(E=\sum_{i=1}^L(x_i-x_{i-1})10^{L-i}\) be its signed jumps. Then \(10E=9F-x_0 10^L+x_L\) where \(F\) consists of the \(L\) emitted digits. Thus \(B_i=80E_i\) for \(1\le i\le6\). For the top block this formula uses the initial digit as \(x_0\) and subtracts the contribution already included in \(A10^hX^6\). At the terminal block \(B_0=9+72G-8q10^{L_0}\), where \(q\) starts its fixed word of value \(G\).

Enumerate the terminal paths for which \(B_0=r_0^2>0\), then reverse the prescribed \(V_1\) from its known end digit. This fixes \(E_1\) and \(r_1=80E_1/(2r_0)\). Keep rational coefficients whose denominators are supported only on 2 and 5, as required by the square identity. From the next known block \(V_2\), reverse every possible path to obtain \(E_2\) and
\[
 r_2=\frac{80E_2-r_1^2}{2r_0},\qquad
 E_3=\frac{r_1r_2}{40}.
\]
Keep exact rational \(r_2\) with the same denominator restriction and integer \(E_3\). The next unsigned word is forced: if \(q\) is its end digit and \(E\) the remaining signed value, its previous digit is \(p=(q-E)\bmod10\) in \([0,9]\). Record the unsigned digit \(|q-p|\), and continue with \(q=p\), \(E\leftarrow(E-(q_{\mathrm{old}}-p))/10\). For \(|E|>1\) its magnitude decreases; each of \(E=\pm1\) terminates within two steps. Once \(E=0\) only leading zeros can remain, and these do not change the recovered integer \(V_3\) or its initial digit. Therefore
\[
 s_3=\frac{V_3-1000s_1s_2}{500(2s_0+1)}
\]
is determined without an upper bound. This uses the signed-word inversion from the prior construction. [Inverse-output reconstruction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/inverse-output-construction.md)

For positive integral \(s_3\), reverse the known \(V_4\) to obtain \(r_4=(80E_4-r_2^2)/(2r_0)\). The leading square \(r_4^2=8c10^{\ell(V_6)+s}\) gives the possible initial digits \(c=2,5,8\) and respective magnitudes \(|r_4|=4\cdot10^t,2\cdot10^t,8\cdot10^t\), with integer \(t\). For each match, \(E_5=r_1r_4/40\) and \(E_6=r_2r_4/40\) reconstruct the last two prescribed groups and their seams. A full path would need each reconstructed unsigned integer to equal its \(V_i\) and the uppermost starting digit to be \(c\).

## Replay

| Exact staged counts | Small terminals | High terminals |
| --- | ---: | ---: |
| First-block states permitted by the coefficient denominators | 7,855 | 97 |
| Positive integral \(s_3\) reconstructions | 1,914,953 | 0 |
| Fourth-block paths checked | 2,917,158 | 0 |
| Fourth roots with the prescribed leading magnitude | 3 | 0 |
| Matching fifth blocks | 0 | 0 |

In the high-terminal box 28 terminal states passed the constant square test. There were 12,700,335 second-block paths; 1,497 gave allowed denominators for \(r_2\), and 1,486 gave an integral \(E_3\). None recovered even an integral \(s_3\). The small-terminal box reached the fifth block three times. For \((s_0,s_1,s_2,s_3)=(0,2,20,960)\), two paths predicted 16,000,000,000 or 20,000,000,000 against the prescribed 1,920,000,000. For \((0,6,206,168)\), the remaining path predicted 8,000,000 against 3,460,800,000.

Run the accompanying standalone source with Node. The same source tests unsigned reconstruction on all 10,000 four-digit words, including leading zeros, and brackets every estimated square root by exact integer squares. The tables count path occurrences, which can represent the same output polynomial more than once. This is an ordinary finite reconstruction under the analytic reduction, not a Lean checker result. [Standalone replay](quartic-input-search.mjs)
