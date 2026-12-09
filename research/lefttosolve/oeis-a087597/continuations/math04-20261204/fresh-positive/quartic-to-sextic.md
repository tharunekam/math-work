# A degree-six extension of partial quartic upper matches

Take a quartic profile \(R=r_0+r_1X+r_2X^2+r_4X^4\), \(S=s_0+s_1X+s_2X^2+s_3X^3\), with signed/unsigned groups at indices 3 through 6 matched including all four seams. Write \(Y=2S+1\) and \(y_0=2s_0+1\). Assume \(r_0\) is positive odd, \(s_0\ge0\), and \(s_1,s_2,s_3>0\). The original terminal and groups 1,2 need not match. Let \(d_2\) be the required digit entering the original group 3 and \(h\) the upper digit after group 6.

Test every extension of the form
\[
  \widehat R=A+KX^2R,\qquad \widehat Y=V+KX^2Y,\qquad K=10^b,\quad b\in\mathbb N,
\]
where \(A\) is signed odd and \(V\) is positive odd. A sign change of the entire \(\widehat R\) does not affect its square. The new input numerator has degree six, second-highest exponent four, and the output index \((\widehat Y-1)/2\) has degree five. The new coefficient at input exponent two equals \(Kr_0\), which must be divisible by four. Since \(r_0\) is odd this forces \(b\ge2\). It then also ensures every positive-degree coefficient of \(\widehat Y\) is even. Group 2 of the new output is proportional to \(VK y_0\), so positive \(V\) is required under the chosen upper orientation.

For each \(i=7,8,9,10\), the signed and unsigned groups are exactly \(K^2 E_{i-4},K^2 B_{i-4}\). These pairs insert \(2b\) zero jumps at the low end of each old word and otherwise preserve every digit, every seam, and the old upper digit \(h\). This uses the group identities \(E_i=-[X^i]R^2/8\) and \(B_i=(5/4)[X^i]Y^2\) for the original positive indices, with the same formulas for the new positive indices. The leading quotient \((Kr_4)^2/(8h)\) is still a power of ten. The new group 6 must exit at the original digit \(d_2\) for the inherited path.

In new group 5 there is no input cross term because \([X^3]R=0\). Thus
\[
  \widehat E_5=K^2 E_1,\qquad \widehat B_5=K^2 B_1+5VKs_3,
\]
where \(E_1=-r_0r_1/4,\ B_1=5y_0s_1\). For each of the ten possible digits entering new group 5, reading \(E_1\) gives its unsigned value \(F\) and exit digit. The scaled word gives \(K^2F\) with the same exit digit. Put \(\Delta=F-B_1\). One needs \(\Delta>0\) and \(V=K\Delta/(5s_3)\). Oddness of \(V\) determines the only possible exponent,
\[
  b=v_2(s_3)-v_2(\Delta).
\]
Check \(b\ge2\), positivity, and divisibility in the formula for \(V\).

New group 6 satisfies
\[
    \widehat E_6=K^2 E_2-AKr_4/4,\qquad \widehat B_6=K^2 B_2,
\]
where \(E_2=-(r_1^2+2r_0r_2)/8\), \(B_2=5(s_1^2+y_0s_2)\). Invert \(B_2\) from the exit digit of new group 5 to \(d_2\), getting each possible signed word \(e\). Inverting \(K^2B_2\) adds zero jumps at the low end and therefore gives exactly \(K^2e\). Consequently
\[
      A=4K(E_2-e)/r_4.
\]
Retain all signed odd integral values. These two steps leave finitely many extensions of the specified form for each upper path, even though \(b,A,V\) had no input bounds.

Finally the units digit \(a_0=((9-A^2)/8)\bmod10\) is forced by \(10\mid\widehat B_0=5(V^2-1)/4\). Read the terminal \((9-A^2)/8-a_0\), checking this \(\widehat B_0\); then read all ten positive groups of \(\widehat R,\widehat Y\) in order and require the expected unsigned values and the upper digit \(h\). Check \(3\mid\widehat R(1)\). The implementation recomputes even the four inherited upper groups. Any success yields the full integer polynomial numerator \(P=(\operatorname{sign}(r_4)\widehat R-3)/2\) and output index \((\widehat Y-1)/2\), to be verified again by constructing their eventual decimal instances directly.

The computational input below is restricted to the positive odd upper profiles from the [quartic linear construction](quartic-linear-construction.md), just before its terminal equality. This subset inherits that construction's old terminal-size and coefficient filters. There is no claim that it includes every quartic upper profile or every degree-six input. The other sextic obstruction concerns second-highest exponent two; these inputs have second-highest exponent four. [Source](quartic_to_sextic.py) · [Receipt](quartic-to-sextic-results.json)
