# Quartic reconstruction with both ends restricted

We use the genuine plateau shape already derived for a denominator-three polynomial input with centered numerator
\[
  R=r_0+r_1X+r_2X^2+r_4X^4
\]
and triangular output with index \(S=s_0+s_1X+s_2X^2+s_3X^3\). Choose \(r_0>0,s_0\ge0\). Then \(s_1,s_2,s_3>0\), and \(r_1,r_2,r_4\ne0\), by the quartic construction. Use \(E_i=-[X^i]R^2/8\) and \(B_i=5[X^i](S^2+S)\) for \(1\le i\le6\). The inverse construction requires every pair to be the signed and unsigned word of decimal digit jumps, with adjoining groups sharing their boundary digit. Denote by \(d_i\) the digit after group \(i\). [Quartic positivity](../pell/quartic-leading-construction.md) · [Signed decimal formula](../pell/inverse-output-construction.md)

The primitive upper coefficient has magnitude \(2,4,8\) times \(10^j\) for \(0\le j<4\). Integrality requires \(4\mid r_4\), and \(20\mid r_1,r_2\) follows from the polynomial coefficient filters. The parity relation \(S^2+S\equiv(R-r_0)/4\pmod2\) implies \(s_3\) even, \(s_2\equiv r_4/4\), and \(s_1\equiv r_2/4-s_2\pmod2\). For an upper boundary digit \(h\in\{2,5,8\}\), the respective primitive leading magnitudes before the decimal shift are 4,2,8. [Decimal normalization](decimal-scale-normalization.md) · [Coefficient filters](polynomial-coefficient-filters.md)

Fix a positive even \(s_3\) and a terminal state \((s_0,r_0,d_0,a_0)\) that realizes \(E_0=(9-r_0^2)/8-a_0, B_0=5s_0(s_0+1)\) starting at units digit \(a_0\). Inverting \(B_6=5s_3^2\) from the allowed upper digit gives every possible \((d_5,E_6)\); division gives \(r_2=-4E_6/r_4\). For each of the ten choices of \(d_3\), reading
\[
 E_4=-(r_2^2+2r_0r_4)/8
\]
determines \((B_4,d_4)\) uniquely. Write \(M=B_4/5\) and \(Z=2s_3\), skipping nonintegral \(M\). The remaining output coefficients satisfy
\[
  s_2^2\equiv M\pmod Z,\quad 1\le s_2\le\lfloor\sqrt{M-Z}\rfloor,\quad s_1=(M-s_2^2)/Z.
\]
Thus each residue can be lifted by an ordinary arithmetic progression. For each pair, invert \(B_5=10s_2s_3\) between endpoints \(d_4,d_5\), and recover \(r_1=-4E_5/r_4\). Reading the three lower groups from \(d_0\) must give
\[
  5(2s_0+1)s_1,\quad 5(s_1^2+(2s_0+1)s_2),\quad
  5((2s_0+1)s_3+2s_1s_2),
\]
ending at \(d_3\). This checks all groups and both ends. Every surviving tuple gives an exact polynomial identity subject to the input index congruence \(3\mid R(1)\); that congruence is checked separately before accepting any answer.

The optional first-three-digits test used by the reconstruction is necessary. Put \(c=r_1/4\), a multiple of five. From the known boundary digits \(d_0,d_4\), the unsigned low three digits of \(E_1=-r_0c,E_5=-r_4c\) depend only on \(c\bmod1000\). Enumerating the two hundred possible residues for \(c\), with its required parity \(c\equiv s_1\pmod2\), gives every possible pair \((B_1,B_5)\pmod{1000}\). This test always retains an exact solution.

For a finite search the 60 terminal states in the prior terminal receipt cover every odd \(r_0\le100{,}000{,}000\), and therefore every \(s_0\le15{,}811{,}387\). Some larger \(s_0\) appear as well. A finite inclusive upper bound on \(s_3\) must be stated together with any numerical result. All other coefficients are then reconstructed by the displayed finite procedure. This algorithm and those degree and endpoint restrictions concern one polynomial shape. No positive identity is asserted here. [Terminal receipt](cubic-terminal-100m.json)
