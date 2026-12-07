# Eight exclusions for quartic plateau inputs

In the integral quartic presentation, the normalized leading magnitudes **4, 20, 40, 80, 200, 800, 2000 and 4000** are impossible. The other coefficient magnitudes and the terminal output index are unrestricted. This is a result about one family of A087597 inputs.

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

There is a stronger transfer after stripping any number of common trailing zeros. The remaining signed and unsigned words agree up to sign modulo 20. Choose the sign of their units digit. Either sign gives the same tens contribution modulo 20, and all higher places vanish. In particular, the stripped words agree in divisibility by four.

## $|r_4|=4$

This argument was found in an independent audit using signed words modulo 20. Here $g=\pm1$. Since $5\mid E_i$ for every $i$, rows 5 and 6 give $5\mid u,v$. As before $s_2$ is odd and $u,v$ have opposite parity. After stripping one common zero, the signed words in rows 5 and 6 are, up to sign, $2(u/5)$ and $2(v/5)$. Exactly one is divisible by four. Their unsigned words are $s_2s_3$ and $s_3^2/2$. Since $s_2$ is odd and $s_3$ is even, each is divisible by four exactly when $4\mid s_3$. This contradicts the mod-20 transfer.

## Odd $g$ divisible by five

Here $s_2$ is odd, and $u,v$ have opposite parity. Rows 5 and 6 give $100\mid E_5,E_6$. Exactly one of these signed words has 2-adic valuation two. Exactly one of the corresponding unsigned words must therefore have valuation two. But $v_2(B_5)=1+v_2(s_3)$ and $v_2(B_6)=2v_2(s_3)$. Either is two precisely when the other is two. This excludes $|r_4|=20$.

## $v_2(g)=1$ and $5\mid g$

Here $s_2,s_3$ are even, so $4\mid B_4$. If $v$ is even, the signed word $E_4$ has 2-adic valuation one and is divisible by five. Its unsigned word would also have 2-adic valuation one. If $v$ is odd, then $v_2(E_6)=3$ and $v_5(E_6)\ge2$. When $v_5(E_6)=2$, transfer gives $v_5(B_6)=2$, whereas $v_5(B_6)=1+2v_5(s_3)$ is odd. When $v_5(E_6)\ge3$, transfer gives $v_2(B_6)=3$, whereas $v_2(B_6)=2v_2(s_3)$ is even. This excludes $|r_4|=40,200$.

## $|r_4|=800$

Write $g=\pm200$. Since $5\mid v$, the signed word $E_6=-4vg$ is divisible by 4000. After stripping three common zeros, the mod-20 transfer gives $4\mid B_6/1000$. Thus $4000\mid 5s_3^2$, so $40\mid s_3$. If $v$ is odd, $v_2(E_4)=1$ and $5\mid E_4$, contradicting $4\mid B_4$. Now $v,u,s_1,s_2$ are even.

Set $v=10z$. Then $100\mid E_4$, so $100\mid B_4$. Reduction of $B_4/5=s_2^2+2s_1s_3$ modulo five gives $5\mid s_2$. Write $s_2=10t$ and $s_3=40w$. We have
$$
E_4/100=-2z^2\mp 2r_0,\qquad B_4/100=5t^2+4s_1w .
$$
Evenness of the first expression forces $t$ even. Thus $4\mid B_4/100$, hence $4\mid E_4/100$ by mod-20 transfer. Since $r_0$ is odd, $z$ must be odd. This gives $v_2(E_2)=1$ and $5\mid E_2$, forcing $v_2(B_2)=1$. But $s_1$ is even and $20\mid s_2$, so $4\mid B_2$.

## $v_2(g)=3$ and $v_5(g)\ge3$

Row 6 gives $10^4\mid E_6$, hence $10^4\mid B_6=5s_3^2$. Thus $100\mid s_3$. If $v$ were odd, row 4 would give $v_2(E_4)=1$ and $5\mid E_4$, contradicting $4\mid B_4$. Thus $v,u,s_1,s_2$ are even.

If $v_5(v)=1$, the two summands of $-E_4$ have 5-adic valuations two and at least three, while both are divisible by eight. Hence $v_5(B_4)=2$. But $B_4/5\equiv s_2^2\pmod{25}$, which rules out 5-adic valuation one for $B_4/5$. Consequently $25\mid v$. Now $1000\mid E_4$ gives $8\mid B_4$. Since $16\mid2s_1s_3$, we get $4\mid s_2$ and then $4\mid B_2$.

If $v_2(v)=1$, then $v_2(E_2)=1$ since $u$ is even, and $25\mid E_2$ since $5\mid u$ and $25\mid v$. This would force $v_2(B_2)=1$. Thus $4\mid v$. Finally $v_2(E_4)=3$ because $32\mid2v^2$ and $v_2(r_0g)=3$. Also $v_5(E_4)\ge3$, hence $v_2(B_4)=3$. Both $s_2^2$ and $2s_1s_3$ are divisible by 16, a contradiction. This excludes $|r_4|=4000$.

## $|r_4|=2000$

The independent audit supplied this argument. Put $g=\pm500$. If $v$ were odd, then $v_2(E_4)=1$ and $5\mid E_4$, in contradiction with $4\mid B_4$. Therefore $u,v,s_1$ are even. Write $u=10U$, $v=10z$. Row 6 gives $10^4\mid E_6=\mp20000z$, hence $100\mid s_3$. Dividing row 4 by 100 gives the odd signed word $-(2z^2\pm5r_0)$. Consequently $v_2(B_4)=2$ and $100\mid B_4$, which imply $v_2(s_2)=1$ and $5\mid s_2$. Now $v_2(B_2)=1$. The signed quotient $E_2/10=-20U^2-r_0z$ must be odd, so $z$ is odd. But $E_6/10^4=\mp2z$ has 2-adic valuation one. The unsigned quotient has the same valuation by the mod-20 transfer. Thus $v_2(5s_3^2)=5$, impossible.

## $|r_4|=80$

The argument and the terminal enumeration are due to the independent quartic audit. Put $g=\eta20$ with $\eta=\pm1$. Odd $v$ gives $v_2(E_4)=1$, contradicting $4\mid B_4$ by mod-20 transfer. Write $u=10U,v=10z$. Row 6 yields $400\mid E_6$ and $400\mid B_6$ (strip 100, then compare modulo four), so $20\mid s_3$. Row 4 has $v_2(E_4)=2$ and $10\mid E_4$. Stripping ten and comparing modulo four shows $v_2(B_4)=2$, hence $v_2(s_2)=1$. Thus $v_2(B_2)=1$, which forces $z$ odd. Indeed $E_2/10=-20U^2-r_0z$.

Now $E_6=-\eta800z$ has 2-adic valuation five. If $5\nmid z$, then $v_5(E_6)=2$, yet $B_6$ has both valuations at least three. Thus $5\mid z$. After stripping $1000$ from this pair the signed quotient is divisible by four, so $v_2(s_3)\ge3$. If $25\mid z$, the pair permits stripping $10^4$. Its signed quotient has 2-adic valuation one while the unsigned quotient is divisible by four, impossible. Therefore $v_5(z)=1$ exactly, and row 6 gives $v_5(s_3)=1$.

Put $v=50V,\ s_3=40C,\ s_2=2B$ with $V,B$ odd and $V,C$ units at five. We claim $5\mid s_1$. Row 3 implies $1000\mid E_3$ and hence $5\mid s_1B$. If $5\nmid s_1$, this forces $5\mid B$. But $50\mid E_2$ implies $50\mid B_2$, since one can strip ten then compare the units modulo five. This would give $5\mid s_1^2+2yB$ and hence $5\mid s_1$, a contradiction. Write $s_1=10A$.

Rows 4, 5 and 1, after stripping respectively 10, 100 and 10 and comparing modulo five, now give
$$
5\mid r_0\ \Longleftrightarrow\ 5\mid B,\quad
5\mid U\ \Longleftrightarrow\ 5\mid B,\quad 5\mid r_0U .
$$
Thus write $r_0=5R,\ U=5U',\ B=5B'$. Row 4 becomes
$$
E_4=-5000V^2-\eta100R,\qquad B_4=500(B'^2+8AC).
$$
After stripping 100, the units imply $5\mid R$. Row 3 becomes $10^4\mid E_3$ and $B_3=200(yC+5AB')$. This gives $5\mid y$, or $s_0\equiv2\pmod5$.

For any odd multiple $r_0$ of 25 the three lowest unsigned terminal digits take precisely the residues
$$
\{120,160,210,230,420,660,710,730\}\pmod{1000}.
$$
In contrast $5s_0(s_0+1)$ with $s_0\equiv2\pmod5$ gives $\{30,280,530,780\}$, a disjoint set. For reproducibility, enumerate the odd multiples $r$ of 25 below 4000. Set $N=(9-r^2)/8$, $d=N\bmod10$, $e=N-d$, where each remainder is least nonnegative. For each of the next three places $i=0,1,2$, put $q=(d+e)\bmod10$, add $10^i|q-d|$ to the unsigned word, and replace $(e,d)$ by $((e-q+d)/10,q)$. Periodicity modulo 4000 follows from $((r+4000)^2-r^2)/8\equiv0\pmod{1000}$. These are exhaustive computations on three digits, independent of coefficient size.
