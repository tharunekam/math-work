# Independent review of the quartic search at fixed leading output coefficient

The separated plateau in this calculation has centered input numerator $R=r_0+r_1X+r_2X^2+r_4X^4$ and cubic output index $S=s_0+s_1X+s_2X^2+s_3X^3$. For each fixed normalized leading output coefficient $s_3>0$, the digit groups bound the other coefficients and give a finite enumeration. The stored computation covers $1\le s_3\le6$. These conclusions apply to the stated support and do not settle the full A087597 root.

| Source | SHA-256 |
|---|---|
| [Quartic construction](../pell/quartic-leading-construction.md) | 02bbb7a19b2f6be52695509c22f442597bc7e58a91e3e0265d6cfbd2d8aea257 |
| [Quartic solver](../pell/quartic_leading_only.py) | 0a55ad7a4120d84d08c2166083a0e13bbfe38479143ce3fcec1be2dd0f0a8dcc |
| [Quartic result](../pell/quartic-leading-only.json) | f644bcee7f5d97c9441b62999420333cfa3a6652cb93d9de680348683d454441 |
| [Reverse digit inversion](../pell/inverse_high.py) | 61b1bfa313e448e7eee08f91fba174704100bd6ac2aae80568afb9cf665d4162 |
| [High-group and signed-word routines](../pell/inverse_cubic.py) | a919930e679fafe4ac7080a92043946160f2839c74d72e268c5dc65acbd5a8e8 |
| [Unsigned path routines](../pell/inverse_cubic_shifts.py) | f5fbc7888acd283919c585f4bc7e3a9ae449a1776cdb81f843818c179fc9df11 |

## Sign and divisibility requirements

Normalize $r_0>0$ by changing the sign of $R$ if needed, and $s_0\ge0$ independently by the involution $S\mapsto -S-1$. Set $y_0=2s_0+1$ and $B_i=[X^i]5(S^2+S)$. All the $B_i$ are nonnegative. Their nonzero internal support agrees with the support of $R^2$ at those degrees, and $[X^i]R^2=-8E_i$ for the signed digit groups $E_i$. In particular, $B_6=5s_3^2>0$ forces $r_2r_4\ne0$. If $r_1=0$, then $B_1=B_3=0$, whence $s_1=0$ and then $s_3=0$, a contradiction. Thus $B_1=5y_0s_1>0$ gives $s_1>0$. Next $B_5=10s_2s_3>0$ gives $s_2,s_3$ the same sign, and $B_3=5(y_0s_3+2s_1s_2)>0$ rules out both negative. This explains positivity of these particular output coefficients while allowing either sign for each nonconstant input-root coefficient.

All $r_1,r_2,r_4$ are divisible by four. The degree-one coefficient $2r_0r_1$ is divisible by eight; then the degree-two coefficient $r_1^2+2r_0r_2$ gives the same conclusion for $r_2$, and the degree-four coefficient $r_2^2+2r_0r_4$ for $r_4$. This uses that $r_0$ is odd. Inverting $B_6$ with the existing leading-group routine therefore preserves all possible sign and magnitude choices for $(r_4,r_2)$.

## Independent bound for the second output coefficient

At the bottom, $r_0^2=9-8a_0-8E_0$ for a units digit $a_0\ge0$. The elementary inequality $|E_0|\le B_0$ gives
$$
r_0^2\le9+8B_0=9+40s_0(s_0+1)=10y_0^2-1.
$$
At group five, $|r_1r_4|/4=|E_5|\le B_5=10s_2s_3$. At group three,
$$
5y_0s_3\le B_3\le19|E_3|=19|r_1r_2|/4 .
$$
Combining these inequalities and cancelling the positive $s_3$ gives $y_0|r_4|\le38s_2|r_2|$. At group four,
$$
5s_2^2\le B_4\le19|E_4|\le \frac{19}{8}(2r_0|r_4|+r_2^2).
$$
Putting $z=s_2/|r_2|>0$, it follows that $40z^2\le 19(76\sqrt{10}\,z+1)$. For $z\ge115$, this is impossible: $19\cdot76\sqrt{10}+19/z<19\cdot76\cdot(19/6)+19/115<40\cdot115\le40z$. Thus taking every $1\le s_2\le115|r_2|$ is an inclusive, conservative bound independent of $s_0,s_1$. The proof uses the upper signed-word constant 19, whose hypotheses apply to each group separately. [Signed digit bound](digit-ratio-review.md)

## Coverage of the final checks

For each top-group path and each $s_2$ in range, inversion of $B_5$ from its known upper endpoint yields every possible $r_1=-4E_5/r_4$ and lower endpoint. For each of the ten possible entering digits of group three, the signed word $-r_1r_2/4$ determines $B_3$. The equation for $B_3$ is exactly
$$
s_1s_2+s_0s_3=(B_3/5-s_3)/2.
$$
The right side is fixed, with $s_1>0$, $s_0\ge0$. The gcd check and modular division enumerate all positive $s_1$ within the resulting finite upper bound and recover the corresponding $s_0$. The code includes the zero-residue case by starting at the positive modulus. It tests the ordinary digit seams of groups two and four, then enumerates the signed group-four paths. The equation $2r_0r_4=-8E_4-r_2^2$ recovers $r_0$. All ten possible original units digits, and the exact signed relations for groups zero, one and two, are then checked. Groups three, five and six have already been fixed. The positivity, integrality and orientation checks are consistent with reconstructing a genuine eventual triangular input.

I ran the supplied program for all six reported leading coefficients. The resulting JSON exactly matched the receipt, with exit code zero and empty standard error. It recorded 1,871,364 linear-coefficient solutions and 37,938 positive odd terminal-root candidates; the largest terminal output-index coefficient recorded at this latter stage was 98,867. No complete identity survived. These are counts within the specified leading interval. No Lean run or unrestricted infinitude proof occurred.
