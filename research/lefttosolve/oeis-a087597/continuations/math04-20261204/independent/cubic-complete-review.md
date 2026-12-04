# Complete exclusion of the cubic plateau

The six cases exclude every genuine denominator-three cubic plateau with a quadratic triangular output index, for **all terminal values and coefficient magnitudes**. Together with the earlier support reduction this excludes the two-positive-exponent input \(P(X)=aX^v+bX^u+c\) under its stated plateau hypothesis \(\deg Q=v+u<2v\). I also reproduced the separate finite computation from a freshly compiled scanner. The global conclusion follows from the valuation proof. The original A087597 infinitude problem remains open.

## Support, zero coefficients and normalization

Normalize \(R=\pm(2P+3)\) to have \(r_0>0\), and use the symmetry \(S\mapsto-S-1\) of the quadratic output index to take \(s_0\ge0\). The constant \(r_0\) is odd and cannot vanish, including when \(P(0)=0\). The plateau has input degree three and output-value degree four, so the second-highest exponent of \(R\) is precisely \(4-3=1\). Thus \(R=r_0+r_1X+r_3X^3\), with zero quadratic coefficient and \(r_1r_3\ne0\). Group one forces \(s_1>0\), and group three forces \(s_2>0\). Terminal value \(s_0=0\) remains allowed.

The leading digit gives \(|r_3|=q10^j\) for \(q=2,4,8\). The decimal scaling theorem applies to the leading coefficient of \(P\), namely \(|r_3|/2\), whose decimal order is also \(j\). With \(h=\lfloor j/3\rfloor\), it descends both polynomials integrally while preserving their support and their constants. Thus \(j=0,1,2\) suffice in the reduced variable.

The coefficient restrictions imply \(4\mid r_1,r_3,\ 5\mid r_1\), and \(5\mid r_0\) when \(5\nmid r_3\). Write \(C=(R-r_0)/4\). Modulo two, each internal signed word \(E_i=-[X^i]R^2/8\) equals \(C_i\), and also equals its unsigned counterpart \(B_i=[X^i]5(S^2+S)\). Degree four gives even \(s_2\). At degree two, \(s_1^2+s_2\equiv C_2=0\bmod2\), giving even \(s_1\). Degrees one and three now give even \(C_1,C_3\). Consequently \(40\mid r_1,\ 8\mid r_3\). Intersecting the nine normalized magnitude choices with this last divisibility leaves exactly \(8,40,80,200,400,800\).

## The six leading magnitudes

For a nonzero signed/unsigned word pair, the smaller of its two valuations at two and five transfers in value **and in the prime or primes attaining it**. This uses the first nonzero decimal digit, which agrees up to sign modulo ten. In particular, equality of the two valuations is a valid transfer case. All the groups used in the contradictions are nonzero.

Write \(y=2s_0+1\). The applicable group pairs are

\[
 E_2=-r_1^2/8,\quad B_2=5(s_1^2+y s_2),\qquad
 E_3=-r_0r_3/4,\quad B_3=10s_1s_2,\qquad
 E_4=-r_1r_3/4,\quad B_4=5s_2^2 .
\]

* For magnitudes \(8,40,200\), \(v_2(E_3)=1\) and \(v_5(E_3)\ge1\). At magnitude eight, the latter uses \(5\mid r_0\). Each gives \(v_2(B_3)=1\), whereas even \(s_1,s_2\) give \(v_2(B_3)\ge3\).
* For magnitude \(400\), \(v_2(E_3)=2\le v_5(E_3)\), again contradicting \(v_2(B_3)\ge3\).
* For magnitude \(80\), \(5\mid r_0\) yields the same contradiction with \(v_2(E_3)=2\). Otherwise \(v_5(E_3)=1<v_2(E_3)\) gives \(v_5(B_3)=1\) and \(5\nmid s_2\). But \(100\mid E_4\), hence \(100\mid 5s_2^2\), which forces \(5\mid s_2\).
* For magnitude \(800\), \(1000\mid E_4\) forces \(1000\mid5s_2^2\), hence \(4\mid s_2\) and \(5\mid s_2\). Now \(v_2(B_3)\ge4\), whereas \(v_2(E_3)=3\) and \(v_5(E_3)\ge2\). A five-adic valuation of at least three would transfer the two-adic valuation three, so \(v_5(E_3)=v_5(B_3)=2\). Since \(5\mid s_2\), this gives \(5\nmid s_1\). Finally \(40\mid r_1\) implies \(100\mid E_2\), hence \(100\mid5(s_1^2+y s_2)\), which forces \(5\mid s_1\).

These arguments cover both signs of the input coefficients and all \(s_0\ge0\). For the earlier two-positive-exponent theorem the second exponent is reduced by setting \(Z=X^u\). Its support and square argument gives \(v/u=3\), with the output index also polynomial in \(Z\). Infinite success along the given powers supplies its polynomial signed-word identity, sufficient for the cubic contradiction. The required stable-output degree is a hypothesis of that reduction. Families outside the plateau and general nonpolynomial indices remain open. [Two-exponent support and sparse-square review](polynomial-coefficient-review.md) · [Decimal normalization review](decimal-scale-normalization-review.md)

## Independent replay of the bounded terminal calculation

For positive odd \(r\), put \(g=(r^2-9)/8\). The terminal identity gives \(E_0=-g-a_0\). The unsigned word \(B_0=5s_0(s_0+1)\) ends in zero, so \(a_0\equiv-g\bmod10\) uniquely determines the units digit. For \(n=g+a_0\) and current digit \(d\), the next digit is the residue \(d-n\bmod10\) in \(0,\ldots,9\). With \(\delta\) its difference from \(d\), the next signed quotient uses \(n'=(n+\delta)/10\). Accumulating \(|\delta|\) recovers \(B_0\) and the next seam digit. The terminal output equation holds precisely when \(1+4B_0/5=(2s_0+1)^2\). The preliminary residue test retains all odd squares modulo 64, and integer comparisons correct the floating square-root estimate in both directions. At the stated limit \(r\le10^8\), \(g\) is at most \(1.25\cdot10^{15}\). The signed-word bound \(B_0\le19|E_0|\) keeps the C++ arithmetic within signed 64-bit range.

The norm estimate \(r^2\le9+40s_0(s_0+1)=10(2s_0+1)^2-1\) proves coverage of every \(s_0\le15{,}811{,}387\). At that last terminal and its successor the bounds are \(9{,}999{,}998{,}987{,}006{,}249\) and \(10{,}000{,}000{,}251{,}917{,}289\), respectively, bracketing \(10^{16}\). Some individual terminals beyond that guaranteed interval can occur in the scan.

I compiled the frozen C++ source into a temporary executable and directed the unchanged Python driver to that executable. The replay completed with exit zero and matched all fields of the stored JSON. It enumerated the 50,000,000 positive odd roots in the inclusive interval \([1,10^8]\), obtaining 60 terminal rows at 57 distinct \(s_0\). The second stage tries all normalized shifts \(0,1,2\), both signs, and each possible start digit of group three. Every surviving product \(s_1s_2=B_3/10>0\) is factored in both orders by visiting all its positive divisors. The driver recorded 6,300 seam choices and 112,490 divisor pairs. Its counter of 728 counts candidate states admitting at least one unsigned path. The implementation does not count the multiplicity of paths through each state. Full signed checks found no identity. No Lean or official checker ran.

| Source or receipt | SHA-256 |
|---|---|
| [Complete cubic obstruction](../fresh-positive/cubic-complete-obstruction.md) | 55d87cfba32d928a2f85975e7850e62e2719c8b5a7f3dcfa94e9867e3b12cc4f |
| [Normalization theorem](../fresh-positive/decimal-scale-normalization.md) | d12fbdd0aa03384457389c378b0d3ca8413f6ecb85bc862dfdfc4aa18a943550 |
| [Terminal driver](../fresh-positive/cubic_terminal_frontier.py) | 6c783dd64510d6be7d18429fca34b28bfdabdf0d34ca0f037be81470006f5bad |
| [C++ terminal scanner](../fresh-positive/quintic_terminals.cpp) | 6278aa9b4729ca8ec64a26ba5b98d15a5f6060d715ce4dc98e774725fe0d797b |
| [Terminal receipt](../fresh-positive/cubic-terminal-100m.json) | aae592a997476f2a73d8dadf087288367393fcb464b90ea53664380ba77fcab2 |
