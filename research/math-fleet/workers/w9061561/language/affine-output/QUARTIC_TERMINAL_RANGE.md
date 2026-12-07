# Terminal-index exclusion in quartic phases 8 and 400

In the normalized integral plateau presentation for A087597, neither $|r_4|=8$ nor $|r_4|=400$ is possible when $0\le s_0\le10{,}000{,}000$. All nonconstant input and output coefficients are unrestricted. The upper limit is inclusive. This is a finite computation concerning the terminal index, with no finite search cutoff on any of those other coefficients. [Quartic construction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/quartic-leading-construction.md)

Let $r$ be the positive odd constant of the centered input polynomial, $Y=2s_0+1$, $t=(9-r^2)/8$, and $a_0=t\bmod10$. The terminal group starts at digit $a_0$. After its one artificial zero is removed, its signed integer is $e=(t-a_0)/10$ and its unsigned integer is $T(s_0)=s_0(s_0+1)/2$. Hence $r^2\le9+80T(s_0)=10Y^2-1$. The digit reached after the entire terminal group is the exact lower boundary digit of group 1. [Terminal construction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/quartic-terminal-construction.md)

One enumeration ranges over every permitted $r$ in this bound. Starting at $a_0$, the next digit is $(a_0+e)\bmod10$. It emits the absolute jump and divides the remaining signed integer by ten after subtracting the signed jump. The resulting unsigned word determines at most one $s_0$. An independent enumeration ranges over every $s_0$ and reads the digits of $T(s_0)$ from most to least significant. From each of the ten prospective upper digits it branches over all legal digit differences, obtains the signed word $e$ and lower digit $a_0$, and checks whether $9-8(10e+a_0)$ is an odd square. An unsigned digit-mask calculation only discards words with no possible path. The two sorted lists of $(s_0,r,\text{upper digit})$ must agree exactly. Integer square roots are certified by consecutive integer-square bounds.

## Magnitude 400

The necessary roots satisfy $r\equiv1,4\pmod5$. Write $u=10U,v=10z,g=100\epsilon,s_1=2A,s_2=10B,s_3=40C$, with $\epsilon=\pm1$. Here $B,z$ are odd, $z,C\equiv\pm2\pmod5$, and $5\nmid A$. The six signed and unsigned coefficient pairs after their common zero suffixes are

$$
\begin{aligned}
 &(-rU,YA), &&(-(20U^2+rz),2A^2+5YB),\\
 &(-4Uz,2(AB+YC)), &&(-(2z^2+\epsilon r),5B^2+8AC),\\
 &(-4\epsilon U,4BC), &&(-4\epsilon z,8C^2).
\end{aligned}
$$

For each terminal tuple, lift $(U,z,B,C,A)$ a decimal digit at a time starting from the two signs. Test group 1 at the known starting digit, and allow all ten possible starting digits independently for groups 2 to 6. The lift includes all ten possible new digits of $A$, including when $5\mid Y$. A sign-changing walk on the signed residue gives the unique candidate unsigned suffix for each starting digit. Every actual integer solution must survive every tested width. [Coefficient derivations and digit restrictions](QUARTIC_PHASE_400_BOUNDS.md) · [Earlier zero-constant case](CUBIC_ZERO_TERMINAL.md)

## Magnitude 8

The established phase conditions imply $5\mid r$. Write $u=5U,v=5z,g=2\epsilon,s_1=A,s_2=2B,s_3=4C$. Here $A,U,z$ are odd. Both $z$ and $C$ are units at five, and $z,C\equiv\pm2\pmod5$ from the sixth group. The fifth pair after one zero reads $-4\epsilon U,8BC$. Its modulo-five condition gives $5\mid U$ exactly when $5\mid B$. If both were divisible, removing one more zero would compare $-2\epsilon(U/5)$ with $4(B/5)C$ up to sign modulo four. Their residues differ because $U$ is odd. Thus $U,B$ are both units at five. [General restrictions](CUBIC_LEADING_COEFFICIENT.md) · [Leading digit conditions](CUBIC_LEADING_DIGITS.md)

The six reduced pairs are
$$
\begin{aligned}
 &(-5rU,5YA), &&(-5(10U^2+rz),5(A^2+2YB)),\\
 &(-10Uz,2(AB+YC)), &&(-(5z^2+\epsilon r/5),2(B^2+2AC)),\\
 &(-4\epsilon U,8BC), &&(-4\epsilon z,8C^2).
\end{aligned}
$$
Group 3 retains one more zero after the displayed stripping. Both signed high orientations are tested. Starting with the exact group-1 boundary digit, subsequent boundary digits can be linked modulo nine because the signed value reduces to the upper digit minus the lower one, and all removed powers of ten equal one modulo nine. The group-1 start is $r^2\bmod9$, using $a_0+E_0=(9-r^2)/8$. Residue zero permits either 0 or 9. For each sign, enumerate both $U,z\bmod9$ with $r+20U+20z+8\epsilon\equiv0\pmod3$, as required by the original input-index integrality. This yields 27 profiles. Every one reaches the required leading digit 8. For each decimal lift there must be a single profile whose permitted endpoint at each group meets its available digit mask. The lifts do not restrict the size or sign of the original integer coefficients.

## Replay

Run `node quartic-terminal-range.cjs 10000000` in this directory. The exact modular survivors at every tested width are retained for each terminal tuple. At ten million there are 25 terminal tuples in magnitude 400 and 15 in magnitude 8. The separate one-million control yields 23 and 14. Every final survivor count is zero. The arithmetic uses exact integers in the safe integer range and checks its large operations at runtime. The result is an ordinary computational certificate. [Replay](quartic-terminal-range.cjs) · [Magnitude-8 lift](quartic-phase-8-terminal-lift.cjs) · [Ten-million receipt](quartic-terminal-range-10000000.json) · [Million-index receipt](quartic-terminal-range-1000000.json)
