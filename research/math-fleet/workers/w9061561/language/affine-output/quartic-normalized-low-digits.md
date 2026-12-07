# Four exclusions for quartic plateau inputs

In the integral quartic presentation, the normalized leading magnitudes **20, 40, 200 and 4000** are impossible. The other coefficient magnitudes and the terminal output index are unrestricted. This is a result about one family of A087597 inputs.

## Setting

Use the centered input polynomial $R=r_0+r_1X+r_2X^2+r_4X^4$ with $r_0$ positive and odd, and the output index $S=s_0+s_1X+s_2X^2+s_3X^3$ with $s_0\ge0$ and $s_1,s_2,s_3>0$. For $1\le i\le6$, let $E_i=-[X^i]R^2/8$ and $B_i=5[X^i](S^2+S)$. The plateau identities realize $E_i,B_i$ as a signed and an unsigned difference word. They have the same number of trailing decimal zeros. Their first nonzero digits agree up to sign modulo ten. See the [quartic construction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/quartic-leading-construction.md) and the [inverse construction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/inverse-output-construction.md).

The [normalization theorem](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/decimal-scale-normalization.md) states when a decimal shift descends to an integral primitive presentation. The valuations in this proof refer to the chosen integral presentation. A shift can change the valuation of its leading coefficient.

Integrality of $E_1=-r_0r_1/4$ forces $4\mid r_1$. Successively applying integrality of $E_2=-(r_1^2+2r_0r_2)/8$ and $E_4=-(r_2^2+2r_0r_4)/8$ gives $4\mid r_2,r_4$. Set $r_1=4u$, $r_2=4v$, $r_4=4g$ and $y=2s_0+1$.

| $i$ | $-E_i$ | $B_i$ |
|---|---|---|
| 1 | $r_0u$ | $5ys_1$ |
| 2 | $2u^2+r_0v$ | $5(s_1^2+ys_2)$ |
| 3 | $4uv$ | $5(2s_1s_2+ys_3)$ |
| 4 | $2v^2+r_0g$ | $5(s_2^2+2s_1s_3)$ |
| 5 | $4ug$ | $10s_2s_3$ |
| 6 | $4vg$ | $5s_3^2$ |

The signed and unsigned words agree up to sign in their units digit, so each $E_i$ is divisible by five. When $5\mid g$, rows 4 and 2 imply $5\mid v,u$. Rows 1, 2, 4 and 3 modulo two give
$$
u\equiv s_1,\qquad v\equiv s_1+s_2,\qquad g\equiv s_2,\qquad s_3\equiv0\pmod2.
$$

For any nonzero pair $E_i,B_i$, the minimum of its 2- and 5-adic valuations and the set of primes attaining that minimum are the same on both sides. In particular, if $100\mid E_i$, then $100\mid B_i$, and $E_i/100$ and $B_i/100$ have the same parity. This follows by comparing the third digit when the common trailing-zero count is two. When it exceeds two, both third digits vanish.

## Odd $g$ divisible by five

Here $s_2$ is odd, and $u,v$ have opposite parity. Rows 5 and 6 give $100\mid E_5,E_6$. Exactly one of these signed words has 2-adic valuation two. Exactly one of the corresponding unsigned words must therefore have valuation two. But $v_2(B_5)=1+v_2(s_3)$ and $v_2(B_6)=2v_2(s_3)$. Either is two precisely when the other is two. This excludes $|r_4|=20$.

## $v_2(g)=1$ and $5\mid g$

Here $s_2,s_3$ are even, so $4\mid B_4$. If $v$ is even, the signed word $E_4$ has 2-adic valuation one and is divisible by five. Its unsigned word would also have 2-adic valuation one. If $v$ is odd, then $v_2(E_6)=3$ and $v_5(E_6)\ge2$. When $v_5(E_6)=2$, transfer gives $v_5(B_6)=2$, whereas $v_5(B_6)=1+2v_5(s_3)$ is odd. When $v_5(E_6)\ge3$, transfer gives $v_2(B_6)=3$, whereas $v_2(B_6)=2v_2(s_3)$ is even. This excludes $|r_4|=40,200$.

## $v_2(g)=3$ and $v_5(g)\ge3$

Row 6 gives $10^4\mid E_6$, hence $10^4\mid B_6=5s_3^2$. Thus $100\mid s_3$. If $v$ were odd, row 4 would give $v_2(E_4)=1$ and $5\mid E_4$, contradicting $4\mid B_4$. Thus $v,u,s_1,s_2$ are even.

If $v_5(v)=1$, the two summands of $-E_4$ have 5-adic valuations two and at least three, while both are divisible by eight. Hence $v_5(B_4)=2$. But $B_4/5\equiv s_2^2\pmod{25}$, which rules out 5-adic valuation one for $B_4/5$. Consequently $25\mid v$. Now $1000\mid E_4$ gives $8\mid B_4$. Since $16\mid2s_1s_3$, we get $4\mid s_2$ and then $4\mid B_2$.

If $v_2(v)=1$, then $v_2(E_2)=1$ since $u$ is even, and $25\mid E_2$ since $5\mid u$ and $25\mid v$. This would force $v_2(B_2)=1$. Thus $4\mid v$. Finally $v_2(E_4)=3$ because $32\mid2v^2$ and $v_2(r_0g)=3$. Also $v_5(E_4)\ge3$, hence $v_2(B_4)=3$. Both $s_2^2$ and $2s_1s_3$ are divisible by 16, a contradiction. This excludes $|r_4|=4000$.
