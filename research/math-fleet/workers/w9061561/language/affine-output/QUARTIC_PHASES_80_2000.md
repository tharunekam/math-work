# Excluding the normalized quartic leading coefficients 80 and 2000

For a genuine centered quartic input \(R=r_0+r_1X+r_2X^2+r_4X^4\) and cubic output index \(S=s_0+s_1X+s_2X^2+s_3X^3\), a strict decimal plateau with either normalized \(|r_4|=80\) or \(|r_4|=2000\) is impossible, for all remaining coefficients. Both signs of \(r_4\) are included. This is an ordinary proof.

Use the previously established normalization and coefficient restrictions. Write \(r=r_0>0\) odd, \(u=r_1/4,\ v=r_2/4,\ g=r_4/4,\ y=2s_0+1,\ a=s_1,\ b=s_2,\ c=s_3\). The integers \(u,v\) are multiples of five. The positive integers \(a,b,c\) satisfy \(c\) even, \(b\equiv g,\ a\equiv u,\ v\equiv u+g\bmod2\). For both phases here \(g\) is even, so \(b\) is even and \(u,v,a\) have the same parity. [Prior quartic derivation and normalization](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/quartic-terminal-construction.md)

The signed internal digit-jump groups \(E_i=-[X^i]R^2/8\) and corresponding unsigned groups \(B_i=5[X^i](S^2+S)\) are as follows.

| \(i\) | \(E_i\) | \(B_i\) |
| --- | --- | --- |
| 1 | \(-ru\) | \(5ya\) |
| 2 | \(-2u^2-rv\) | \(5(a^2+yb)\) |
| 3 | \(-4uv\) | \(5(yc+2ab)\) |
| 4 | \(-2v^2-rg\) | \(5(b^2+2ac)\) |
| 5 | \(-4ug\) | \(10bc\) |
| 6 | \(-4vg\) | \(5c^2\) |

A trailing zero digit of a signed or unsigned word is a zero jump, since the magnitude of every jump is below 10. Thus any trailing power of ten divides both, and it can be stripped without disturbing the remaining correspondence. The resulting pair still satisfies \(B\equiv\pm E\bmod20\). Choose the sign to agree at the units position. Higher digit changes then contribute multiples of 20. In particular, after stripping known zeros one can transfer divisibility by 2, 4 or 5.

For either phase, if \(v\) were odd, \(E_4\) would have 2-adic valuation one and be divisible by 5. Strip one zero. The unsigned quotient \(B_4/10\) would be odd, contrary to \(4\mid B_4\) since \(b,c\) are even. Hence \(u=10U,\ v=10z\) and \(a\) is even.

## The phase \(|r_4|=2000\)

Here \(g=\pm500\). We have \(E_6=\mp20000z\), so \(10000\mid B_6=5c^2\) and \(100\mid c\). Also \(E_4=-100(2z^2\pm5r)\), with odd parenthesis. Stripping two zeros gives \(100\mid B_4,\ \nu_2(B_4)=2\). Thus \(5\mid b\), by reducing \(b^2+2ac\) modulo 5. Since \(4\mid c\) and \(a\) is even, \(\nu_2(B_4)=2\) forces \(\nu_2(b)=1\). It follows that \(B_2=5(a^2+yb)\) has 2-adic valuation one. The signed quotient \(E_2/10=-20U^2-rz\) is odd, so \(z\) is odd. Now \(E_6/10000=\mp2z\) is 2 modulo 4, and the unsigned quotient must likewise be 2 modulo 4. This gives \(\nu_2(B_6)=5\), impossible for \(5c^2\).

## The phase \(|r_4|=80\)

Here \(g=\pm20\). Since \(E_6=\mp800z\) is divisible by 400, removing two zeros and transferring divisibility by 4 gives \(400\mid B_6\), so \(4\mid c\) and \(5\mid c\). The signed fourth group is \(E_4=-20(10z^2\pm r)\) with odd parenthesis. Strip one zero and use the congruence modulo 4 to find \(\nu_2(B_4)=2\), hence \(\nu_2(b)=1\). As before \(B_2\) has 2-adic valuation one, so \(E_2/10=-20U^2-rz\) is odd and \(z\) is odd.

If \(5\nmid z\), \(E_6\) has exactly two trailing zeros. But \(5c^2\) has at least three, a contradiction. Therefore both groups allow three zeros to be removed. If \(\nu_2(c)=2\), then \(B_6/1000\) has 2-adic valuation one while \(E_6/1000\) is divisible by 4, which is impossible. Thus \(\nu_2(c)\ge3\). If \(25\mid z\), then four zeros may be removed; \(E_6/10000\) has 2-adic valuation one whereas \(B_6/10000\) is divisible by 4. This too is impossible. We conclude \(z=5V\) with \(V\) odd and prime to 5. Since \(E_6\) now has exactly three trailing zeros, the 5-adic valuation of \(c\) must be exactly one. Write \(c=40C,\ 5\nmid C\) and \(b=2B\), with \(B\) odd.

The third signed group \(-2000UV\) is divisible by 1000. Hence \(5\mid ab\): in \(B_3=5(yc+2ab)\) the first summand inside the parentheses is already divisible by 5. The second signed group \(-200U^2-50rV\) is divisible by 50. After removing one zero and transferring divisibility by 5, \(50\mid B_2\). Thus \(5\mid a^2+yb\). If \(5\mid b\) this gives \(5\mid a\). If \(5\nmid b\) the preceding \(5\mid ab\) gives the same conclusion. Put \(a=10A\).

The following comparisons now all use the same terminal digit correspondence.

* For group 4, \(E_4=-20(250V^2\pm r)\) and \(B_4=20(B^2+200AC)\). Strip one zero and reduce modulo 5. Then \(5\mid r\) exactly when \(5\mid B\).
* For group 5, \(E_5=\mp800U\) and \(B_5=800BC\). Strip two zeros and reduce modulo 5. Since \(5\nmid C\), \(5\mid U\) exactly when \(5\mid B\).
* For group 1, \(E_1=-10rU\) and \(B_1=50yA\). Strip one zero and reduce modulo 5 to obtain \(5\mid rU\).

Hence \(r=5R,\ u=50U',\ b=10B'\). The fourth pair becomes
\[
 E_4=-5000V^2\mp100R,\qquad B_4=500(B'^2+8AC).
\]
Strip two zeros and reduce modulo 5 to obtain \(5\mid R\), hence \(25\mid r\). Moreover \(E_3=-10000U'V\), so \(10000\mid B_3=200(yC+5AB')\). As \(5\nmid C\), this forces \(5\mid y\) and \(s_0\equiv2\bmod5\).

These two restrictions disagree in the terminal group. Put \(K=(9-r^2)/8\) and \(a_0=K\bmod10\) in \([0,9]\). The signed terminal group \(K-a_0\) must generate \(B_0=5s_0(s_0+1)\) starting at the units digit \(a_0\). Write \(r=25x\) with \(x\) odd. Its square modulo 64 is one of \(1,9,\ldots,57\), and \((9-625x^2)/8\bmod1000\) is fixed by this residue. The table gives all possible unsigned last three digits. At each of the three positions, choose the new digit \(d'=(d+E)\bmod10\), append the absolute jump \(|d'-d|\), remove this signed jump from \(E\), divide by ten and continue at \(d'\). Start from \(E=K-a_0,\ d=a_0\); the plus sign is the archived low-to-high convention. [Original terminal decoder](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/inverse_cubic.py)

| \(x^2\bmod64\) | \(K\bmod1000\) | \(a_0\) | \(B_0\bmod1000\) |
| ---: | ---: | ---: | ---: |
| 1 | 923 | 3 | 120 |
| 9 | 298 | 8 | 710 |
| 17 | 673 | 3 | 730 |
| 25 | 48 | 8 | 160 |
| 33 | 423 | 3 | 420 |
| 41 | 798 | 8 | 210 |
| 49 | 173 | 3 | 230 |
| 57 | 548 | 8 | 660 |

None of these unsigned residues is 30 modulo 250. Yet \(s_0=5j+2\) gives \(5s_0(s_0+1)=125j(j+1)+30\equiv30\bmod250\). This contradiction excludes the entire phase.

The new deductions use the December 4 centered coefficient and signed-word machinery. W870 independently reviewed both phase proofs and independently reproduced the terminal table. These phase exclusions alone do not prove finiteness for every cubic output index or prove the infinitude of A087597. [Cubic-output context](QUARTIC_INPUT_SEARCH.md)
