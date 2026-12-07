# Quintic inputs and degree-four output indices

I find the finite reconstruction valid for each fixed positive leading output coefficient \(s_4\), including negative values of the interior coefficient \(s_2\). The top-state calculation excludes \(1\le s_4<400\). The two valuation contradictions in the separately frozen addendum also exclude \(s_4=400\). This covers the degree-five input branch of the denominator-three polynomial plateau. The original A087597 infinitude problem remains open. This review used ordinary mathematics and local integer arithmetic, with no Lean or official checker run.

## Hypotheses and top filters

Take \(R=\pm(2P+3)=r_0+r_1X+r_2X^2+r_3X^3+r_5X^5\), normalized by \(r_0>0\) odd. Write \(S=\sum_{i=0}^4s_iX^i\), normalized by \(s_0\ge0\). The registered class here has triangular input index \(P(10^k)/3\), and its eventual difference polynomial \(Q=S(S+1)/2\) has degree eight. In the plateau construction the groups \(B_i=[X^i]5(S^2+S)\) are nonnegative. They give signed words \(E_i=-[X^i]R^2/8\) for \(0<i\le8\). Each has \(|E_i|\le B_i\le19|E_i|\). The leading coefficient \(s_4\) is positive because \(S\) cannot reach \(-1/2\) on the positive real axis while \(Q\) has nonnegative coefficients. Groups one and seven give \(s_1,s_3\ge0\). Group eight forces \(r_3r_5\ne0\).

The earlier polynomial restrictions give \(4\mid r_1,r_2,r_3,r_5\), \(5\mid r_1,r_2,r_3\), and \(5\mid r_0\) when \(5\nmid r_5\). For an independent parity check, write \(R=r_0+4C\) with \(C(0)=0\). At each internal group \(E_i=-r_0 C_i-2[X^i]C^2\equiv C_i\bmod2\). Absolute and signed decimal digits have the same parity, so \(B_i\equiv C_i\bmod2\). Comparing \(S^2+S\) with \(C\) at positions eight, six, four, five, three, two and one gives even \(s_4,s_3,s_2\), \(8\mid r_5,r_3\) and \(r_1/4\equiv r_2/4\equiv s_1\bmod2\).

The number of trailing decimal zeros is the same in \(B_i\) and \(E_i\). At their first nonzero position the digits agree up to sign modulo ten. Thus if \(v_p(E_i)\le v_{p'}(E_i)\), with \(\{p,p'\}=\{2,5\}\), then \(v_p(B_i)=v_p(E_i)\). This assertion concerns the smaller valuation, or both valuations on equality.

* If \(v_2(r_5)=3\), the formula \(E_5=-(r_5r_0+r_2r_3)/4\) gives \(v_2(E_5)=1\), \(5\mid E_5\). This contradicts \(4\mid B_5=10(s_4s_1+s_3s_2)\).
* For **any** \(4\mid s_4\), \(B_4=5(s_2^2+2s_1s_3+(2s_0+1)s_4)\) is divisible by four. An odd \(r_2/4\) gives \(v_2(E_4)=1\) from \(E_4=-(r_2^2+2r_1r_3)/8\), while \(25\mid E_4\). This proves the implementation's \(8\mid r_2,r_1\) filter in its entire range. The argument does not require an extra factor of five in \(s_4\) or \(r_5\).
* When \(20\mid s_4\) and \(5\mid r_5\), \(100\mid E_4,E_6\), so \(100\mid B_4,B_6\). In \(B_6/5=s_3^2+2s_4s_2\) this first forces \(5\mid s_3\), then \(B_4/5\) forces \(5\mid s_2\). Consequently \(500\mid B_6\), \(25\mid B_5\), and \(8\mid B_5\). If \(v_2(r_5)=4\), then \(v_2(E_5)=2\); each possibility \(v_5(E_5)=1\) or \(v_5(E_5)\ge2\) contradicts a divisibility of \(B_5\). If \(v_5(r_3)=1\) and \(v_5(r_5)\ge2\), then \(v_5(E_6)=2<v_2(E_6)\), contradicting \(125\mid B_6\).
* In the same branch put \(b_2=v_2(r_3)\), \(j=2b_2-3\). The strict comparison \(2b_2<4+v_2(r_5)\) prevents cancellation in \(E_6=-(r_3^2+2r_5r_1)/8\). The two five-adic lower bounds in the program ensure \(j=v_2(E_6)\le v_5(E_6)\). If \(j<v_2(s_4)+2\), then \(2^{j+1}\mid2s_4s_2\), so the odd integer \(j\) cannot equal \(v_2(B_6)\). This also covers \(s_3=0\).

I replayed the original top program through 400 and matched the complete stored JSON. I also generated its high rows independently by descending through the digits of \(5s_4^2\) from each possible leading digit \(h=2,5,8\), trying every predecessor at distance equal to the next difference digit. For each resulting \(E_8\), I tested both signs of each allowed leading magnitude and checked that \(r_3=-4E_8/r_5\) is a multiple of four. This gave exactly the same 1,970 distinct rows over all 400 inputs. The successive rejection counts were 1,664, 234, 46, 16 and 6. The remaining four rows all have \(s_4=400\), seam digit zero, leading digit eight and pair \((r_5,r_3)=\pm(800,-4000)\) or \(\pm(8000,-400)\).

## Fixed-leading finiteness

Put \(a=|r_5|,\ b=|r_3|,\ z=s_3,\ v=|s_2|\). From groups seven, six and four in order one obtains

\[
 |r_2|\le Mz,\qquad
 2a|r_1|\le40(z^2+2s_4v)+b^2,\qquad
 v^2+2s_1z+(2s_0+1)s_4\le Kz^2+Lv+N,
\]

where \(M=40s_4/a,\ K=19(M^2+40b/a)/40,\ L=38bs_4/a,\ N=19b^3/(40a)\). In particular the middle bound is valid for either sign of \(s_2\). For \(z\ge Z>0\), the positive quadratic root bound applied to \(v/z\) yields \(v\le Vz\). Put \(J=K+LV/Z+N/Z^2\); it bounds \(2s_1/z\) and \((2s_0+1)s_4/z^2\) from above. The lower inequality from group six gives \( |r_1|\ge\eta z^2\) with \(\eta=((40/19)(1-2s_4V/Z)-b^2/Z^2)/(2a)\), whenever positive. The terminal square gives \(r_0<4(2s_0+1)\). Substitution in \(r_1^2\le8B_2+2r_0|r_2|\) and division by \(z^3\) gives exactly

\[
 \eta^2 z\le 10J^2/Z+40JV/s_4+8JM/s_4.
\]

The integer square-root ceiling in the code is outward. It leaves \(V,J\) bounded as \(Z\) doubles, and \(\eta\) tends to \(20/(19a)>0\). The first strict contradiction is therefore a finite upper bound. The top receipt gives \(z<536{,}870{,}912\) for \(|r_5|=800\) and \(z<67{,}108{,}864\) for \(|r_5|=8000\).

At fixed \(z\) the decoder recovers \(r_2\) from group seven, tries both signs of every permitted \(s_2\) within its derived bound, then solves for \(r_1\) using group six. For each of the ten possible starts of group four it knows \(W=B_4/5-s_2^2=(2s_0+1)s_4+2s_1z\). For positive \(z\), the linear congruence and interval for \(s_1\) give every pair \((s_1,s_0)\). If \(z=0\), group seven has no jumps, so \(r_2=0\). Then \(W\) fixes \(s_0\), and group five has signed value \(-r_5r_0/4\), justifying reconstruction from the terminal candidates in that branch. Group five must match the adjacent seam digits. The bottom pass checks the terminal value, groups one through three, and the remaining seam. These steps prove finite coverage at a fixed \(s_4\) without external bounds on the other coefficients. They give no uniform bound on \(s_4\).

## Closure at 400 and the separate partial search

All four rows satisfy \(40\mid r_1,r_2,\ 2\mid s_1,\ 10\mid s_2,s_3\). For \(|r_5|=800\), \(E_5=\mp200(r_0-5r_2)\) has \(v_2=3,\ v_5\ge2\). Since \(125\mid B_5\), the five-adic valuation cannot equal two. Thus \(v_2(B_5)=3\). As \(16\mid400s_1\), it follows that \(v_2(s_2)=v_2(s_3)=1\). Now \(v_2(B_6)=2\), whereas \(E_6=-200(10000\pm r_1)\) is divisible by 1000 and forces \(8\mid B_6\).

For \(|r_5|=8000\), \(E_6=-2000(10\pm r_1)\) has \(v_2=5,\ v_5\ge4\). After removal of four common decimal zeros, parity agreement gives \(32\mid B_6\). Hence \(32\mid s_3^2\) and \(8\mid s_3\). But \(E_3=-(r_0r_3+r_1r_2)/4\) has \(v_2=2,\ v_5\ge2\), forcing \(v_2(B_3)=2\). In fact \(8\mid B_3=5((2s_0+1)s_3+2s_1s_2)\). Both arguments work for either simultaneous choice of signs.

The separate numerical progress file records all four rows through admissible \(s_3\le1000\), empty candidate lists and an explicit incomplete-scope flag. I inspected those fields without replaying the resumable sweep. The two algebraic contradictions above establish closure at 400 using every \(s_3\), including zero. No exhaustive numerical run up to either large cutoff is part of this result.

| Source or receipt | SHA-256 |
|---|---|
| [Quintic construction](../fresh-positive/quintic-construction.md) | e0ddf447c9c1ad4937d6357638d50ab6012ec5c5b4ffd81e34e46f56a39f0151 |
| [Top enumeration](../fresh-positive/quintic_frontier.py) | 4de51bd7f79621dff460e2300c46c2e4190fb505f4c9b2c3f6b8fefdbc73359f |
| [Interior reconstruction](../fresh-positive/quintic_reconstruct.py) | 440865900abd991b30f14763c15487d9dbfd7562a6d3700e8d81d36f23959958 |
| [Top receipt](../fresh-positive/quintic-top-results.json) | 8f89838cfe96e072b65d4e4e33c9178928ef1224783279d287ae5ea22014b33c |
| [Closure at 400](../fresh-positive/quintic-400-closure.md) | 70329efe7c70c9f6b114f6fc897018f22f5a987d81946b36374954851cefed1f |
| [Partial enumerative receipt](../fresh-positive/quintic-400-progress.json) | 9d1de311c71286dc6e5646ab3133bd2874652dc8fca5db4fabb53aaa6c47bf25 |
