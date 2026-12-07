# A finite coefficient bound in the normalized quartic phase of magnitude 400

Assume an integral plateau presentation for A087597 with centered input quartic coefficient of magnitude 400 and cubic output index. Then the normalized cubic leading coefficient satisfies $|s_3|\ge480$. The calculation excludes every value $|s_3|<480$ in this phase, with arbitrary remaining integer coefficients. It combines the established low-digit restrictions, a tighter bound on the quadratic output coefficient, and an exhaustive ordinary-integer digit calculation. The [subsequent uniform root census](QUARTIC_ROOT_BOUND.md) raises this lower bound to 920. The unrestricted A087597 statement remains open. [Prior quartic construction and earlier fixed-leading census](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/quartic-leading-construction.md)

## Normalization and digit signs

Write
$$
R(X)=r+40UX+40zX^2+400\epsilon X^4,\qquad
S(X)=(Y-1)/2+2AX+10BX^2+40CX^3,
$$
where $\epsilon=\pm1$. We take $r$ positive and odd. Replacing $R$ by $-R$ leaves every coefficient of $R^2$, the terminal input digit, and the leading input digit unchanged. Both possible signs of its quartic coefficient are included after this choice. The eventual nonnegative orientation of the input triangular index can be taken independently. Replacing $S$ by $-S-1$ leaves $S^2+S$ fixed coefficientwise and negates $(Y,A,B,C)$ together. The two orientations have the same unsigned words, including the constant word. We may therefore take $C>0$. Group 5 then gives $B>0$, group 1 gives $YA>0$, and group 3 forces $Y,A>0$. The groups are nonzero by the quartic construction. In particular the chosen orientation has $S(0)\ge0$. [Original digit reconstruction and sign conventions](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/inverse-output-construction.md)

The leading term $R_4^2/8=20000$ fixes the upper input digit at 2. From the signed-to-unsigned group correspondence, the following are the signed and unsigned integers after the indicated common powers of ten have been stripped. Removing a zero leaves the digit at that boundary unchanged.

| Group | Common power | Signed integer | Unsigned integer |
| --- | ---: | --- | --- |
| 0 | $10$ | $(t-a_0)/10$ | $(Y^2-1)/8$ |
| 1 | $10$ | $-rU$ | $YA$ |
| 2 | $10$ | $-(20U^2+rz)$ | $2A^2+5YB$ |
| 3 | $100$ | $-4Uz$ | $2(AB+YC)$ |
| 4 | $100$ | $-(2z^2+\epsilon r)$ | $5B^2+8AC$ |
| 5 | $1000$ | $-4\epsilon U$ | $4BC$ |
| 6 | $1000$ | $-4\epsilon z$ | $8C^2$ |

Here $t=(9-r^2)/8$ is an integer and $a_0$ is its least nonnegative residue modulo 10. The lower starting digit of group 0 is exactly $a_0$. Since $X=10^k\equiv1\pmod3$ and the input index is $(\pm R-3)/6$, a genuine tuple also requires $r+U+z+\epsilon\equiv0\pmod3$.

The established phase restrictions make $B,z$ odd and $C,z$ units at five. Group 1 gives $A\equiv U\pmod2$. For completeness, group 6 has signed residue $4\pmod8$ and its unsigned integer is $0\pmod8$. Orient the signed word so the units digit has positive sign. In subtracting the signed from the unsigned word, all changes at or above the hundreds place contribute multiples of eight. The tens difference can contribute $4\pmod8$ only if its unsigned digit is odd. Consequently $8C^2\equiv12\pmod{20}$, so $C\equiv\pm2\pmod5$. Group 6 modulo five gives $z\equiv\pm2\pmod5$. If $5\mid A$, group 2 forces $5\mid r$. Group 4 would then have a signed unit at five paired with an unsigned multiple of five. Hence $r,A$ are units at five. Group 2 gives $rz\equiv\pm2A^2\pmod5$ and therefore $r\equiv\pm1\pmod5$. [Phase restrictions, including the proof that $5\nmid C$](CUBIC_LEADING_COEFFICIENT.md)

## Bounds uniform in the other coefficients

Write $E,D$ for the signed and unsigned integers of any nonzero group. The established sharp estimate $|E|\le D\le19|E|$ implies $D<20|E|$. Groups 1, 3 and 5 give
$$
r|U|\le YA,\qquad AB+YC<40|Uz|,\qquad |U|\le BC.
$$
The inequality $(AB+YC)^2\ge4ABYC$ now gives
$$
4r|U|BC\le4ABYC<1600U^2z^2.
$$
Since $U\ne0$, this proves $r<400z^2$. By group 4,
$$
5B^2\le5B^2+8AC<20|2z^2+\epsilon r|<8040z^2 .
$$
Thus $B<41|z|$. Group 3 also gives $A<40C|z|$. Finally $|z|\le2C^2$ follows directly from group 6. These bounds apply to every compatible tuple for each fixed $C$. The earlier construction gives the signed-word estimate and an exhaustive fixed-leading method with a more conservative coefficient bound. [Sharp signed-word estimate](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/independent/digit-ratio-review.md)

## Complete digit reconstruction

The only positive $C<12$ allowed by the residue test are $2,3,7,8$. Starting from upper digit 2, the leading unsigned group $8C^2$ determines all possible signed group-6 values. For $C=7$, its digits start with 39. The first jump forces $2\to5$, from which a jump of nine is impossible. The other values give exactly the following possibilities.

| $C$ | $8C^2$ | Possible $|z|$ | Inclusive search ceiling for $B$ | Inclusive search ceiling for $A$ |
| ---: | ---: | --- | --- | --- |
| 2 | 32 | 7 | 287 | 560 |
| 3 | 72 | 17 | 697 | 2040 |
| 7 | 392 | none | — | — |
| 8 | 512 | 123 or 127 | 5043 or 5207 | 39360 or 40640 |

For each allowed $B$ and each boundary digit returned by group 6, the unsigned word $4BC$ determines all possible $U$ and all lower boundary digits of group 5. From each prospective lower digit of group 3, its signed value $-4Uz$ uniquely yields the unsigned value $d_3$ and upper digit. Only $A$ giving a positive odd integer $Y=(d_3/2-AB)/C$ can survive. Its unsigned group 4 then yields all $r=-\epsilon(E_4+2z^2)$ and the digit to match to group 3. The early magnitude test uses $5B^2+8AC<20(2z^2+r)$ and $r|U|\le YA$. It accepts a proposed $A$ if any of the compatible group-3 possibilities meets this necessary bound. Finally groups 0, 1 and 2 are decoded from their signed values. Their unsigned integers and the last boundary digit must match the same tuple.

The stored replay counts the following intermediate survivors after fixing both upper phases and every preceding filter. The magnitude column enforces the exact group-1 and group-2 absolute-value inequalities. No row reaches the terminal unsigned equality.

| $C$ | High paths including both signs | Group 5 | Group 4 | Group 3 | Magnitude | Terminal | Full |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 486 | 425 | 61 | 0 | 0 | 0 |
| 3 | 2 | 828 | 2373 | 162 | 9 | 0 | 0 |
| 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 8 | 4 | 16668 | 351507 | 38424 | 7793 | 0 | 0 |

Run `node quartic-phase-400.cjs` from this directory. The program checks both directions of digit reconstruction on all 10,000 four-digit words, including initial zeros. It independently enumerates every $z$ and lower digit in the full group-6 bounds, expands the two input-polynomial orientations and two output-index orientations, and checks the reduced coefficient formulas. The potentially large terminal square is evaluated with arbitrary-precision integers. The recorded JSON is the stdout of the exact script evaluated with the V8 JavaScript engine. This is an ordinary computational certificate. [Program](quartic-phase-400.cjs) · [Recorded output](quartic-phase-400.json)
