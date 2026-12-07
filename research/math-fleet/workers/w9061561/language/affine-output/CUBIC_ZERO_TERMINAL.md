# Cubic output indices with zero constant term

For every fixed integer cubic \(S\) with positive leading coefficient and \(S(0)=0\), only finitely many triangular integers \(m\) satisfy \(D(m)=T_{S(10^k)}\) with nonnegative index. Here \(D\) is the adjacent absolute decimal difference and \(T_n=n(n+1)/2\). All three nonconstant coefficients are unbounded. The registered A087597 problem ranges over arbitrary triangular outputs.

The unrestricted polynomial reduction and normalized exclusions leave a genuine quartic \(R=r+r_1X+r_2X^2+r_4X^4\), with \(r>0\) odd, and a normalized cubic \(s_0+s_1X+s_2X^2+s_3X^3\), \(s_0=0\), \(s_1,s_2,s_3>0\). The possible remaining magnitudes of \(r_4\) are 8, 400 and 8000. Write \(r_1=4u,\ r_2=4v,\ r_4=4g\). The earlier signed-word construction gives \(B_0=5s_0(s_0+1)=0\), so every jump in the terminal group vanishes and \(E_0=0\). Thus \(r^2=9-8a_0\) for a decimal units digit \(a_0\). The only possibilities are \((r,a_0)=(1,1),(3,0)\). The low boundary digit of group one is still \(a_0\). Parameter shifts preserve the zero constant. [Global reduction and residual phases](CUBIC_LEADING_COEFFICIENT.md) · [Prior terminal formula](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/quartic-terminal-construction.md)

In phase 8 the fourth signed word is \(-2v^2-rg\), where \(5\mid v\) and \(g=\pm2\). Its unsigned word is divisible by five, so \(5\mid r\). In phase 8000 use the principal theorem's \(g=\pm2000,\ u=10x,\ v=100V,\ s_1=10A,\ s_2=20B,\ s_3=400C,\ 5\nmid C\). After stripping respectively three, four and one decimal zeros in groups four, five and one, the signed/unsigned pairs are, up to the indicated signs,
\[
 (-2(10V^2\pm r),\,2(B^2+20AC)),\quad
 (\pm8x,\,8BC),\quad(-rx,\,5(2s_0+1)A).
\]
A signed word and its unsigned partner are divisible by five together. Thus \(5\mid r\iff5\mid B\iff5\mid x\), while \(5\mid rx\). This forces \(5\mid r\). Both phases are impossible for \(r=1,3\). W870 supplied the phase-8000 deduction.

## The remaining magnitude 400

By the principal theorem write \(g=100\eta,\ \eta=\pm1,\ u=10U,\ v=10z,\ s_1=2A,\ s_2=10B,\ s_3=40C\), with \(z,B\) odd and \(5\nmid C\). In order from group one through six, strip respectively \(1,1,2,2,3,3\) decimal zeros. The remaining necessary signed/unsigned pairs are
\[
\begin{aligned}
 &(-rU,A),&&(-20U^2-rz,\,2A^2+5B),\\
 &(-4Uz,\,2(C+AB)),&&(-2z^2-\eta r,\,5B^2+8AC),\\
 &(-4\eta U,\,4BC),&&(-4\eta z,\,8C^2).
\end{aligned}
\]
The zero suffix of group one also leaves its known terminal digit \(a_0\) unchanged. In each other group allow all ten low boundary digits independently. Every genuine solution therefore passes these relaxed word constraints.

For a signed integer \(e\) and known lower input digit \(d\), the next higher digit is \(d'=(d+e)\bmod10\). Its jump is \(j=d'-d\). Emit \(|j|\) into the unsigned suffix and replace \(e,d\) by \((e-j)/10,d'\). For \(t\) steps this uniquely gives the unsigned word modulo \(10^t\) from the signed residue and starting digit. In particular group one determines \(A\bmod10^t\) from \(r,U,a_0\). Enumerate \(U,z,B,C\bmod10^t\), including signed parameters via their residues, by appending one digit to each surviving component at each stage. Both signs \(\eta\) start at width zero. Testing only surviving lifts loses no possible tuple since any valid suffix restricts to its shorter suffix. The arithmetic is exact; all computed integer expressions at these four widths are below \(2^{53}\).

| \(r\) | Modulo 10 | Modulo 100 | Modulo 1,000 | Modulo 10,000 |
| --- | ---: | ---: | ---: | ---: |
| 1 | 64 | 170 | 28 | 0 |
| 3 | 0 | 0 | 0 | 0 |

All positive counts have \(\eta=+1\). The source also independently computes allowed signed residues by reading an unsigned word in the opposite direction while retaining every legal decimal walk. The two methods match on the complete survivor lists. Green_follow independently rederived the equations, checked the terminal digit and reproduced each count with a separate residue enumerator. Thus no normalized phase remains. [Standalone exhaustive replay](cubic-zero-terminal.mjs)
