# A necessary condition on the leading coefficient of a cubic output index

Let $T_j=j(j+1)/2$ and let $D(m)$ be the ordinary adjacent-digit difference. Fix $S\in\mathbb Z[X]$ of degree three with positive leading coefficient $a$. If $\nu_2(a)\le\nu_5(a)+1$, only finitely many triangular inputs $m$ satisfy $D(m)=T_{S(10^k)}$ for $k\ge0$ and $S(10^k)\ge0$. This includes every monic cubic, every cubic with odd positive leading coefficient, and every cubic whose leading coefficient becomes twice an odd number after removing its trailing decimal zeros. It imposes no restrictions on the lower coefficients.

## Reduction to a quartic input

Use the [unrestricted polynomial-output reduction](POLYNOMIAL_OUTPUT_DEGREES.md) with output degree $d=6$. Its square-coset step, its borrowed-block theorem, and the two endpoint exclusions work for arbitrary positive degree here. On a putative infinite family the square root $R$ has degree four or five. The fixed output has nonnegative coefficients after writing $Q(X)=T_{S(10X)}$. The constant of $S$ is nonnegative. Its linear and quadratic coefficients are nonnegative, by the signs of $Q_1$ and $Q_5$.

The coefficient $Q_3$ is positive, since it includes the positive term $(S(0)+1/2)10^3a$ and the nonnegative product of the linear and quadratic coefficients. If $R$ has degree five, the zero coefficients of $R^2$ in degrees nine, eight and seven successively force $R=r_5X^5+r_1X+r_0$, contradicting the required nonzero degree-three coefficient. In degree four, degree seven gives $R=r_4X^4+r_2X^2+r_1X+r_0$. The nonzero degree-three coefficient of its square gives $r_1r_2\ne0$. Since $r_0$ is odd, the degree-one and degree-five coefficients of the square are nonzero. The inverse-block correspondence therefore makes the linear and quadratic output-index coefficients strictly positive.

Integer forward shifts clear denominators. W125's [decimal-scale normalization](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/decimal-scale-normalization.md) justifies every backward shift on all input and output coefficients. Thus the normalized leading output coefficient $s_3$ differs from $a$ by a power of $10^3$. In particular $\nu_2(s_3)-\nu_5(s_3)=\nu_2(a)-\nu_5(a)$. The [December 4 independent review](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/independent/quartic-linear-review.md) gives the list of primitive leading coefficients and the parity hypotheses.

## Arithmetic of the three remaining leading coefficients

Choose the sign of $R$ so that $r_0$ is positive and odd. Write $r_1=4u,r_2=4v,r_4=4g$, $Y=2s_0+1$, and take $s_1,s_2,s_3>0$. The established normalized hypotheses include $5\mid u,v$, even $s_3$, and $s_1\equiv u$, $s_2\equiv g$, $v\equiv u+g\pmod2$. The needed unsigned groups $B_i$ and signed groups $E_i$ are

| $i$ | $B_i$ | $E_i$ |
|---|---|---|
| 1 | $5Ys_1$ | $-r_0u$ |
| 2 | $5(s_1^2+Ys_2)$ | $-2u^2-r_0v$ |
| 3 | $5(Ys_3+2s_1s_2)$ | $-4uv$ |
| 4 | $5(s_2^2+2s_1s_3)$ | $-2v^2-r_0g$ |
| 5 | $10s_2s_3$ | $-4ug$ |
| 6 | $5s_3^2$ | $-4vg$ |

Each $E_i$ is a decimal sum of signed digits whose absolute digits give $B_i$. Hence $10^h\mid E_i$ if and only if $10^h\mid B_i$. After stripping such a common suffix of zeros the two quotients agree up to sign modulo 20. To see this, choose the sign of their units digit. Changes of sign in higher places contribute even multiples of ten, and do not affect this congruence.

The primitive possibilities for $|r_4|$ are $4,8,20,40,80,200,400,800,2000,4000,8000$. The elementary normalized phase exclusions remove $4,20,40,80,200,800,2000,4000$. Their proofs cover both signs and are recorded in the [low-digit exclusions](https://github.com/tharunekam/math-work/blob/0431381b1117bc4e51f89f58ae9723e976fc1454/research/math-fleet/workers/w9061561/language/affine-output/quartic-normalized-low-digits.md) and the [terminal exclusions](https://github.com/tharunekam/math-work/blob/7afd6b55453b82118aa6469ac60ffc08db17c6d4/research/math-fleet/workers/w9061561/language/affine-output/QUARTIC_PHASES_80_2000.md). We prove that every surviving phase requires $\nu_2(s_3)\ge \nu_5(s_3)+2$.

### Leading magnitude eight

Here $g=\pm2$. Since $s_2,s_3$ are even, $4\mid B_4$ and thus $4\mid E_4=-2v^2\mp2r_0$. Hence $v$ is odd. If $25\mid v$, then $100\mid E_6=\mp8v$ and after stripping two zeros $E_6/100$ has 2-adic valuation one. The same would be true of $B_6/100$, giving $\nu_2(B_6)=3$, impossible for $5s_3^2$. Thus $\nu_5(v)=1$. After stripping one zero, $E_6/10$ is divisible by four and is a unit at five. So $B_6$ is divisible by forty and has 5-adic valuation one. Consequently $\nu_2(s_3)\ge2$ and $\nu_5(s_3)=0$.

### Leading magnitude four hundred

Here $g=\pm100$. The parity rules give even $s_2,s_3$, and $4\mid B_4$ forces $v$ even through $E_4=-2v^2-r_0g$. Thus $u,v,s_1$ are even. Write $u=10U,v=10z,s_1=2A$. The sixth signed group is $\mp4000z$. Hence $1000\mid B_6$ and $s_3=20c$. After stripping three zeros the signed and unsigned quotients are $\mp4z$ and $2c^2$. Comparison modulo four makes $c$ even, giving $s_3=40C$.

The fourth signed group is $-100(2z^2\pm r_0)$, so $100\mid B_4$ and $B_4/100$ is odd. Since $20\mid s_3$, the first fact forces $5\mid s_2$ and hence $s_2=10B$. The term $2s_1s_3$ is divisible by eight, so $\nu_2(B_4)=2$ forces $B$ odd. Then $B_2/10=2A^2+5YB$ is odd. The signed quotient $E_2/10=-(20U^2+r_0z)$ makes $z$ odd. The sixth group after stripping three zeros now reads $\mp4z$ and $8C^2$. Their reductions modulo five give $5\mid z$ if and only if $5\mid C$. If both were divisible by five, stripping four zeros would give signed and unsigned quotients $\mp2(z/5)$ and $20(C/5)^2$. These disagree up to sign modulo four because $z$ is odd. Thus $5\nmid C$. We have $\nu_5(s_3)=1$ and $\nu_2(s_3)\ge3$.

### Leading magnitude eight thousand

Here $g=\pm2000$. As above $4\mid B_4$, so $v$ is even. Then $u$ and $s_1$ are even, and we can write $u=10x$, $v=10z$. The sixth signed group is $\mp80000z$. Its four trailing zeros transfer to $B_6$, and its quotient after stripping them is divisible by four. It follows that $40000\mid B_6$, so $200\mid s_3$.

The fourth signed group is $-200(z^2\pm10r_0)$. If $z$ is odd, stripping two zeros gives $\nu_2(B_4)=3$. This is impossible since $32\mid2s_1s_3$ and a square cannot have valuation three. If $5\nmid z$, stripping two zeros shows $\nu_5(B_4)=2$. But $B_4/5\equiv s_2^2\pmod{25}$ cannot have valuation one. Thus $10\mid z$ and $v=100V$.

Now $E_4=-2000(10V^2\pm r_0)$ has valuation four at two and $1000\mid E_4$. After stripping three zeros, $\nu_2(B_4)=4$. Thus $\nu_2(s_2)=2$. From $1000\mid B_4$ and $200\mid s_3$ we get $5\mid s_2$, giving $s_2=20B$ with $B$ odd. Since $100\mid E_2$, the unsigned second group implies $5\mid s_1$, so $s_1=10A$. Write $s_3=200c$. After stripping five zeros the sixth pair reads $\mp8V$ and $2c^2$, hence $c$ is even and $s_3=400C$.

Strip one, two and three zeros in groups one, two and three respectively. The signed and unsigned quotients, up to the overall sign of each signed entry, are
$$
 (r_0x,5YA),\qquad (2x^2+r_0V,5A^2+YB),\qquad (4xV,2(AB+YC)).
$$
The first pair gives $x\equiv A\pmod2$. The second gives $V\equiv A+1\pmod2$ since $B$ is odd. The third gives $A\equiv C\pmod2$. Thus $V$ and $C$ have opposite parity.

The sixth pair after stripping five zeros reads $\mp8V$ and $8C^2$. If $5\mid C$, then $100\mid8C^2$ and $100\mid8V$. Strip these two further zeros and compare modulo four. The first quotient is divisible by four precisely when $16\mid8V$, and the second precisely when $16\mid8C^2$. Thus $V$ and $C$ would have the same parity, a contradiction. Therefore $\nu_5(s_3)=2$ and $\nu_2(s_3)\ge4$.

## Conclusion

Every surviving normalized phase requires $\nu_2(a)-\nu_5(a)\ge2$. This proves finiteness under the stated hypothesis. Equivalently, after stripping all trailing decimal zeros from the original leading coefficient, its remaining integer must be divisible by four for an infinite family to be possible.

The same valuation-gap hypothesis also gives finiteness for $S\in\mathbb Z[1/10][X]$ when the specialized indices are nonnegative integers. For one sufficiently large fixed $C$, all nonconstant coefficients of $S(10^C X)$ are integers. Any integer specialization at an exponent at least $C$ then forces $S(0)$ integral. The resulting integer cubic has the same valuation difference at its leading coefficient.

This is an ordinary mathematical proof. It gives no effective largest exponent. The normalization and original plateau classification are from W125 and the December 4 continuation. The newer inverse-input reduction, normalized exclusions and three residual-phase arguments are from the W9061561 continuation. The original unrestricted A087597 infinitude conjecture remains open.
