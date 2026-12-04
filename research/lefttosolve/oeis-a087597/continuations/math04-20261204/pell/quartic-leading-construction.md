# A quartic construction from the leading output coefficient alone

Consider an input centered numerator \(R=r_0+r_1X+r_2X^2+r_4X^4\) with \(r_0>0\), and a cubic output index \(S=b_0+b_1X+b_2X^2+b_3X^3\), normalized by \(b_0\ge0\). The input index is \((\pm R-3)/6\); the orientation chosen at infinity makes it nonnegative. We use the notation \(B_i=[X^i]5(S^2+S)\) and signed groups \(E_i\) from the [inverse construction](inverse-output-construction.md). The required degrees are those of a genuine plateau, and \([X^i]R^2=-8E_i\) at every positive index below eight. Thus each \(B_i\) is nonnegative, \(|E_i|\le B_i\le19|E_i|\), and \(E_i=0\) exactly when \(B_i=0\). [Sharp word estimate](../independent/digit-ratio-review.md)

Put \(y_0=2b_0+1\). All three nonconstant output coefficients must be strictly positive. First \(B_1=5y_0b_1\ge0\). If \(b_1=0\) then \(E_1=0\) forces \(r_1=0\), and \(E_3=0\) would contradict \(B_3=5y_0 b_3\ne0\). Likewise \(b_2=0\) would give \(E_5=0\), hence \(r_1=0\). The inequality \(B_5=10b_2 b_3\ge0\) then gives \(b_2,b_3\) the same sign. Both negative would contradict \(B_3=5(y_0b_3+2b_1b_2)\ge0\).

Fix \(b_3>0\). The high group \(B_6=5b_3^2\) and its ending digit \(h\in\{2,5,8\}\) list finitely many \(r_4,r_2\) as in the cubic case, using \(r_2r_4=-4E_6\). Both are nonzero. Integrality of \(E_1=-r_0r_1/4\) forces \(4\mid r_1\). Integrality of \(E_2=-(r_1^2+2r_0r_2)/8\) then forces \(4\mid r_2\), and \(E_4=-(r_2^2+2r_0r_4)/8\) forces \(4\mid r_4\). This explains reuse of the cubic high-group enumerator.

We have \(|r_1r_4|/4=|E_5|\le10b_2b_3\). The coefficient at position three gives
\[
  5y_0b_3\le B_3\le19|r_1r_2|/4,\qquad
  y_0\le38b_2|r_2|/|r_4|.
\]
The terminal relation implies \(r_0^2\le9+8B_0=9+40b_0(b_0+1)<10y_0^2\). Since \(B_4=5(b_2^2+2b_1b_3)\),
\[
 40 b_2^2\le19(r_2^2+2r_0|r_4|)
            \le19r_2^2+1444\sqrt{10}\,b_2|r_2|.
\]
Consequently \(b_2<115|r_2|\). For example, at \(z=115\), \(40z^2-1444(19/6)z-19>0\), and the left side is increasing beyond that point; \(\sqrt{10}<19/6\). The program allows the harmless inclusive boundary.

For each permitted \(b_2\) invert \(B_5\) downward from the digit already fixed by \(B_6\), recovering all prospective \(r_1\). Decoding \(E_3=-r_1r_2/4\) from each possible lower digit gives \(B_3\). Solve the exact linear equation
\[
  b_1 b_2+b_0 b_3=(B_3/5-b_3)/2
\]
in \(b_1>0\), \(b_0\ge0\) by the indicated residue modulo \(b_3/\gcd(b_2,b_3)\). Next invert \(B_4\) with both seam digits known to obtain \(r_0=(-8E_4-r_2^2)/(2r_4)\). The terminal equation and the signed groups at positions one and two complete the test, including every seam. This is finite at each fixed \(b_3\) without any input bounds on the other seven coefficients.

For the smallest leading values \(1\le b_3\le6\), the computation found 1,871,364 linear-coefficient solutions, 37,938 positive odd terminal-root occurrences, and zero exact identities. The largest terminal output index among these positive-root occurrences was 98,867. The leading bound applies only to this reported computation. [Exact program](quartic_leading_only.py) · [Receipt](quartic-leading-only.json)
