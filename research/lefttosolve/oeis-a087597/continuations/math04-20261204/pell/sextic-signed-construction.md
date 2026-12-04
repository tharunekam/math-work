# Constructing sextics with a signed quartic output index

Let \(R=r_0+r_1X+r_2X^2+r_6X^6\) be the signed centered numerator of a genuine plateau input, taking \(r_0>0\), and let \(S=b_0+b_1X+b_2X^2+b_3X^3+b_4X^4\) be the output index with \(b_0\ge0\). Set \(y_0=2b_0+1\). As in the [inverse construction](inverse-output-construction.md), \(B_i=[X^i]5(S^2+S)\ge0\), and the signed input-digit values \(E_i\) satisfy \([X^i]R^2=-8E_i\) for \(0<i<12\). A group has \(E_i=0\) precisely when \(B_i=0\).

The case \(r_1=0\) reduces to the cubic in \(X^2\). Indeed \(B_1=5y_0b_1=0\) and \(B_7=10b_3 b_4=0\) then force \(b_1=b_3=0\). Assume henceforth \(r_1\ne0\). Then \(b_1>0\) and \(b_3 b_4>0\). The missing coefficient of \(X^5\) in \(R^2\) implies
\[
   b_1 b_4+b_2 b_3=0.
\]
Thus \(b_2<0\). Since \(B_3=5(y_0b_3+2b_1b_2)\ge0\), necessarily \(b_3>0\) and \(b_4>0\). In particular the interior negative coefficient is compulsory in this case.

Fix only \(b_4\). At the high group \(B_8=5b_4^2\), the equality \(r_2r_6=-4E_8\) and the allowed high digits determine finitely many \(r_6,r_2\). Integrality of \(E_1=-r_0r_1/4\), \(E_2=-(r_1^2+2r_0r_2)/8\), and \(E_6=-r_0r_6/4\) forces \(4\mid r_1,r_2,r_6\), justifying reuse of the cubic high-group list. Unlike the quartic input case, position four contains an isolated square:
\[
 E_4=-r_2^2/8,\qquad B_4/5=y_0 b_4+2b_1b_3+b_2^2.
\]
Each of the ten possible starting digits fixes \(B_4\) exactly. Write \(c=-b_2>0\). Since \(b_1=cb_3/b_4\), putting \(W=B_4/5\) gives
\[
 c^2\le W,\qquad b_4\mid cb_3,\qquad
 2cb_3^2\le b_4(W-c^2-b_4).
\]
Thus \(c,b_3\) have finite ranges with no coefficient cutoff, \(b_1\) is fixed, and \(y_0=(W-2b_1b_3-c^2)/b_4\) must be a positive odd integer. Check nonnegativity of the other unsigned group coefficients. The zero group at position five leaves its input digit fixed. Inverting \(B_7=10b_3b_4\) down from the high seam gives \(r_1=-4E_7/r_6\). The endpoints of group six then recover all prospective \(r_0=-4E_6/r_6\) using \(B_6=5(b_3^2-2cb_4)\). Finally check the terminal group and positions one, two and three up through the designated start of the pure-square group. This exhausts all coefficients at each fixed \(b_4\).

For \(1\le b_4\le12\), the program found 430 nonnegative-coefficient solutions after the pure-square test, five positive odd terminal-root occurrences, and zero identities. The largest terminal index among those 430 solutions was 786. The computation assumes \(r_1\ne0\); the separate cubic result covers the even-dilation case for these same leading values. The algorithm permits greater leading values. [Exact program](sextic_signed.py) · [Receipt](sextic-signed.json)
