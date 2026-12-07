# A uniform bound on the normalized quartic terminal root

Every compatible positive constant \(r\) of the normalized centered input quartic exceeds \(94{,}000{,}000\), in all three residual phases of the cubic-output problem. Thus for every integer cubic \(S\) of positive leading coefficient with \(S(0)\le14{,}862{,}704\), only finitely many triangular inputs \(m\) satisfy \(D(m)=T_{S(10^k)}\) with nonnegative index. In magnitude 400 the normalized cubic leading coefficient also has magnitude at least \(920\), with all lower coefficients unrestricted. A [separate leading-word argument](QUARTIC_8000_LEADING_BOUND.md) uses the same root bound to prove \(s_3\ge15{,}200\) in magnitude 8000. [Plateau presentation and the previous leading bound](QUARTIC_PHASE_400_BOUNDS.md) · [Ten-million terminal-index exclusion](CUBIC_TERMINAL_BOUND.md)

## Complete terminal-root census

Choose the sign of the input square root so that \(r>0\) is odd. In magnitude 400 it is necessary that \(r\equiv1,4\bmod5\). Its terminal jump word is fixed by
\[
t=(9-r^2)/8,\qquad d=t\bmod10,\qquad e=(t-d)/10.
\]
Starting at \(d\), the signed value \(e\) determines the unsigned word and its upper boundary digit. If this value equals \(T_s=s(s+1)/2\), then \(s=S(0)\). The earlier theorem excludes every \(s\le10{,}000{,}000\), so it is enough to consider larger triangular values.

Loop over the \(18{,}800{,}000\) positive odd roots \(r\le94{,}000{,}000\) in the two permitted residue classes. The direct decoder repeatedly takes the next digit \((d+e)\bmod10\). A second decoder independently computes \(t,e\) with arbitrary precision, reads the ordinary magnitude digits of \(e\), and incorporates their original sign. At each place with magnitude digit \(b\), accumulated carry \(c\) and lower physical digit \(d\), write \(d+\operatorname{sign}(e)b+c=d'+10c'\) with \(0\le d'\le9\). Emit \(\lvert d'-d\rvert\) and continue with \(d',c'\). Treat missing magnitude digits as zero until the carry vanishes. This is direct base-ten addition with carries. The two decoders agree on the exact unsigned integer and upper physical digit for every root in the loop.

An exact square-residue filter modulo \(11\cdot13\cdot17\cdot19\) accelerates the triangular test. Every remaining square is certified by its arbitrary-precision consecutive-square bounds. Only \((s,r,d_{\rm upper})=(17{,}987{,}324,56{,}306{,}219,7)\) remains above the prior terminal cutoff. Inverting the unsigned word reproduces its original signed integer and lower digit. Its magnitude-400 decimal lift has \(32,96,0\) surviving states at widths one through three. Thus the root bound holds independently of the nonconstant coefficients. [Terminal signed digits and residue lifts](QUARTIC_TERMINAL_RANGE.md)

## Other magnitudes and the constant-coefficient consequence

The two other residual magnitudes, 8 and 8000, both require \(5\mid r\). Run the same independently cross-checked census on the \(9{,}400{,}000\) positive odd multiples of five through \(94{,}000{,}000\). There is no triangular unsigned terminal word above \(T_{10{,}000{,}000}\). The earlier theorem excludes all smaller terminal indices, so no normalized quartic root up to this bound survives in any phase. [Magnitude-8 divisibility](QUARTIC_TERMINAL_RANGE.md) · [Magnitude-8000 divisibility and fixed-index reduction](CUBIC_TERMINAL_BOUND.md)

If \(s=S(0)\ge0\), its terminal root must satisfy \(r^2\le 10(2s+1)^2-1\). For \(s=14{,}862{,}704\) the right side is \(8{,}835{,}999{,}402{,}172{,}809\), below \(94{,}000{,}001^2=8{,}836{,}000{,}188{,}000{,}001\). This proves finiteness for all nonnegative constants through \(14{,}862{,}704\). At the next integer the square bound becomes \(8{,}836{,}000{,}591{,}189{,}209\). Negative constants were excluded by the borrowed-block theorem. The same denominator-clearing argument as in the ten-million theorem extends this conclusion to cubics in \(\mathbb Z[1/10][X]\) at integral nonnegative specializations. [Constant root inequality](QUARTIC_TERMINAL_RANGE.md) · [Negative constants and denominator clearing](CUBIC_TERMINAL_BOUND.md)

## Consequence for the normalized leading coefficient

Use \(S=(Y-1)/2+2AX+10BX^2+40CX^3\), \(R=r+40UX+40zX^2+400\epsilon X^4\), \(A,B,C,Y>0\). The first group implies \(r|U|\le YA\). The unsigned third group is \(D_3=2(AB+YC)\). Therefore
\[
16BC|U|\,r\le16ABYC\le 4(AB+YC)^2=D_3^2.
\]
For each candidate \(C\), exact inversion of \(8C^2\) from the upper digit 2 gives the finite sign, \(z\) and boundary possibilities of group 6. Invert group 5 for every odd \(B\le41|z|\) to find \(U\). The unsigned values of group 3 then follow from its signed integer \(-4Uz\) by trying each of the ten possible lower digits. The largest even value gives an upper bound for \(D_3\). The replay evaluates the displayed quotient using arbitrary-precision integer division at every high path.

| \(C\) | Group-6 paths | Group-5 paths | Upper bound for \(r\) |
| ---: | ---: | ---: | ---: |
| 12 | 8 | 66,854 | 22,935,994 |
| 13 | 6 | 43,356 | 35,259,154 |
| 17 | 12 | 165,510 | 91,846,627 |
| 18 | 2 | 40,158 | 92,947,389 |
| 22 | 0 | 0 | no high path |

The earlier bound excludes \(C<12\), and \(C\equiv2,3\bmod5\) is necessary. The table covers every remaining possibility below 23. This proves \(\lvert s_3\rvert\ge40\cdot23=920\). If the original positive leading coefficient \(a_3\) has \(v_5(a_3)=3q+1\), its normalized coefficient is \(a_3/10^{3q}\). An infinite family therefore requires \(a_3\ge920\cdot10^{3q}\) in this residue class, for arbitrary original constant coefficient. [Scale invariance](CUBIC_COEFFICIENT_VALUATIONS.md)

Run the signed-magnitude cross-check and the high-group bounds together in this directory.

~~~sh
node quartic-terminal-root-census.cjs --cross-check
node quartic-terminal-root-census.cjs --cross-check --five-roots
~~~

The JSON records every remaining terminal tuple, every modular lift count and the high-group witnesses achieving the largest computed bounds. This is an ordinary computational certificate. [Replay](quartic-terminal-root-census.cjs) · [Magnitude-400 stdout](quartic-phase-400-root-bound.json) · [Magnitudes 8 and 8000 stdout](quartic-five-root-bound.json)
