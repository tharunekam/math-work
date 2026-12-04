# A quartic construction at fixed primitive linear input coefficient

Use the centered quartic \(R=r_0+r_1X+r_2X^2+r_4X^4\) and cubic output index \(S=s_0+s_1X+s_2X^2+s_3X^3\) from the [quartic terminal construction](quartic-terminal-construction.md). Use its notation for signs and boundary digits. After choosing \(r_0>0,s_0\ge0\), the three positive-degree output coefficients are strictly positive. The previously proved normalization leaves eleven possible magnitudes of \(r_4\). Both signs are allowed. The coefficient \(r_1\) must be a nonzero multiple of twenty.

Fix any such signed \(r_1\). For each primitive \(r_4\) and each digit \(d_4\), reading \(E_5=-r_1r_4/4\) uniquely gives \(B_5,d_5\). Factor \(B_5/10=s_2s_3\) in all positive ways. Read the possible signed words of \(B_6=5s_3^2\) starting at \(d_5\) and ending at the digit specified by \(r_4\). They give \(r_2=-4E_6/r_4\); retain its required multiples of twenty. The parity conditions \(2\mid s_3\), \(s_2\equiv r_4/4\), \(s_1\equiv r_1/4\), \(s_1+s_2\equiv r_2/4\) may be imposed.

For each digit \(d_2\), read \(E_3=-r_1r_2/4\) to obtain \(B_3,d_3\). Then
\[
    (2s_0+1)s_3+2s_1s_2=B_3/5.
\]
In particular \(s_1\) is determined modulo \(s_3/\gcd(s_2,s_3)\). Enumerate the positive representatives within both bounds
\[
  2s_1s_2\le B_3/5-s_3,\qquad
  20s_1\le19\sqrt{10}\,|r_1|.
\]
For the second bound, \(r_0^2\le9+8B_0=10(2s_0+1)^2-1\) follows from \(E_0=(9-r_0^2)/8-a_0\), \(a_0\ge0\) and \(|E_0|\le B_0\). Moreover \(5(2s_0+1)s_1=B_1\le19|E_1|=19r_0|r_1|/4\). These imply the strict form of the displayed bound. The first bound gives \(s_0\ge0\) in the linear equation.

Now \(B_4=5(s_2^2+2s_1s_3)\). Invert the signed words between \(d_3,d_4\); each gives \(r_0=(-8E_4-r_2^2)/(2r_4)\). Before this inversion, the bound \(r_0\le U=\lfloor\sqrt{10(2s_0+1)^2-1}\rfloor\) gives the inexpensive necessary inequalities
\[
   r_2^2-2U|r_4|\le8B_4\le19(r_2^2+2U|r_4|).
\]
They follow respectively from \(|E_4|\le B_4\) and \(B_4\le19|E_4|\). For each positive odd integral \(r_0\) left, the unique possible units digit is \(a_0=((9-r_0^2)/8)\bmod10\). Indeed \(E_0\) is a multiple of ten since the unsigned group \(B_0=5s_0(s_0+1)\) is. Reading \(E_0,E_1,E_2\) must match \(B_0,B_1,B_2\), ending at \(d_2\). This completes all group checks. A putative result is accepted only when \(3\mid R(1)\) and is then a full denominator-three polynomial identity.

Thus fixing the single primitive coefficient \(r_1\) gives an exhaustive finite construction, with **no imposed upper bound on the terminal, \(s_3\), or any other coefficient**. A numerical execution over a bounded range of \(r_1\) addresses that range only. This proof of finiteness at fixed \(r_1\) does not decide whether some other \(r_1\) yields an identity.
