# The first zero and all possible cancellations at matching rank three

Let $m,n\ge3$ be integers. Write $F(t)=\mathbb E\exp(tC_{3,m,n})$ in its domain of convergence and continue the rational function in $t$. Use $s=3t/(mn)$ for the scale on which the first pole is 1. This is a refinement of Wästlund's Proposition 15, which proves a zero-free unit disk. Section 4.1 of the same paper illustrates an unreduced common factor at a noninteger parameter. The facts below determine the smallest zero for every integer rank-three board and exclude all cancellations at this rank.

On square boards of sizes 3 through 20 the project had already [isolated a simple positive zero of least modulus](https://github.com/tharunekam/math-work/blob/a00fe06841c40cc826f974d8b40b4fc6578be442/research/lefttosolve/arxiv-2602.07563/FINITE_SQUARE_ORIGIN.md), including the rank-three square. The project had previously derived the reciprocal cubic from Wästlund’s physical recurrence and represented it exactly by a nonnegative three-state matrix. Its positive diagonal and directed cycle give a simple dominant Perron eigenvalue. Its entries decrease as either dimension grows, so Perron comparison also implies the positivity, simplicity, and dimension monotonicity of the inverse first numerator root. The direct product computation here identifies that root, treats every possible integer pole cancellation, and quantifies its distance from $mn/2$. [Archived three-state realization](https://github.com/tharunekam/math-work/blob/a00fe06841c40cc826f974d8b40b4fc6578be442/research/lefttosolve/arxiv-2602.07563/three_state_realization.py).

## The nearest complex zero is real, positive, and simple

Set $J(t)=(mn-2t)((m-1)n-t)(m(n-1)-t)$ and $P(t)=J(t)-t^2$. The denominator $Q(t)$ is the six-factor expression (36) in Wästlund. Recurrence (41) gives the exact identity
$$
 F(t)=mn(m-2)(m-1)(n-2)(n-1)P(t)/Q(t).
$$
The cubic coefficient of $J$ and $P$ is $-2$, as in the factored expression (38). The displayed expansions (37) and (38) print the opposite leading sign. The constant above restores $F(0)=1$. The accompanying symbolic calculation independently derives the identity from (41).

There is exactly one $r=r_{m,n}\in(0,1/2)$ satisfying
$$
 (1-2r)[m(1-r)-1][n(1-r)-1]=r^2.                     \tag{1}
$$
In fact the ratio of the left side to $r^2$ decreases strictly from infinity to zero. All three factors in the numerator are positive and strictly decreasing there. Thus the equality is transverse and $mn r$ is a simple zero of $P$. When $|t|=mn x$ with $0<x<1/2$, the reverse triangle inequality applied to each of the three positive linear factors of $J$ gives $|J(t)|\ge J(mn x)$. For $x<r$, the right side strictly exceeds $|t|^2$. For $x=r$, equality in the first factor requires $t=mn r>0$. Consequently $mn r$ is the unique zero of $P$ having minimum modulus.

## On integer boards every denominator factor survives

The six possible denominator roots in (36) comprise four types under transposition. Evaluation of the same fixed numerator gives
$$
\begin{aligned}
 P(mn/3)&=(mn/3)^2\left((2m-3)(2n-3)/3-1\right)>0,\\
 P((m-1)n/2)&=\frac{(m-1)n^2}{4}\,((m+1)n-3m+1)>0,\\
 P((m-2)n)&=2n^2((4-m)n-2)\ne0,\\
 P((m-1)(n-1))&=(m-1)(n-1)(-2mn+3m+3n-3)<0 .
\end{aligned}
$$
For the second line the final factor is $(m+1)(n-3)+4$. In the third line the final factor is at least 1 when $m=3$, and at most $-2$ when $m\ge4$. In the fourth line the final factor is $-3-3(m-3)-3(n-3)-2(m-3)(n-3)$. Transposition gives the other two evaluations. This includes repeated denominator factors on the thin and square boards. In particular the minimum-modulus numerator zero above is an actual zero of the rational continuation, and every root of $Q$ is an actual pole with its full listed multiplicity.

The four evaluations also classify **all** cancellations in the rational continuation in the board dimensions for real $m,n\ge3$. The first, second and fourth values retain the same strict signs on this full real parameter range. Hence a numerator/denominator common root occurs exactly on $m=4-2/n$ or $n=4-2/m$. These are the two transposes of the curve containing Wästlund’s noninteger example. On the first curve the common root is $t=(m-2)n<mn/2$, so it is exactly the simple positive first numerator root from (1). The other curve is symmetric. The curves intersect only at $m=n=2+\sqrt2$, where the two denominator factors coincide and one power cancels. The root is still simple in the numerator. The rational continuation at these noninteger dimensions is used only as an algebraic parameter family.

## Sharp universal radius and a large-board limit

For fixed $x\in(0,1/2)$, the ratio in (1) increases strictly in each of $m,n$. Its unique crossing $r_{m,n}$ therefore increases strictly in each dimension. The best uniform normalized zero-free open disk has radius $3r_{3,3}$, attained only at the $3\times3$ board. Here $r_{3,3}$ is the unique root in $(0,1/2)$ of $9r^3-16r^2+10r-2=0$. At $x=7/18$, the ratio is $2(11m-18)(11n-18)/441\ge 50/49$. Hence every board is zero-free on the **closed** normalized disk $|s|\le 7/6$. At $x=5/12$, the ratio is $(7m-12)(7n-12)/150$, at least $128/75$ when $m,n\ge4$. This sharper bound is the one used in the independent all-rectangles cumulant proof.

In fact the position of that zero has an explicit error bound for every rectangle. Set $a=1/2-1/m$, $b=1/2-1/n$, $\delta=1/2-r_{m,n}$, $D=mn\delta$, and $D_0=mn/[2(m-2)(n-2)]$. Rearranging (1) gives
$$
 \frac D{D_0}=(1-2\delta)^2\frac a{a+\delta}\frac b{b+\delta}.
$$
These three factors belong to $(0,1)$. Their individual deficits from 1 are at most $4\delta$, $\delta/a$, and $\delta/b$. Since $a,b\ge1/6$, the deficit of their product is at most $16\delta$. Also $D_0\le9/2$ and $0<\delta<D_0/(mn)$. Thus the first zero in physical coordinates is
$$
 mn r_{m,n}=\frac{mn}{2}-\frac{mn}{2(m-2)(n-2)}+E_{m,n},
 \qquad 0<E_{m,n}\le\frac{324}{mn}.
$$
When both dimensions tend to infinity this gives $mn/2-1/2+o(1)$. When $n\ge3$ is fixed and $m\to\infty$ it gives $mn/2-n/[2(n-2)]+O_n(1/m)$. The finite error estimate also covers rectangles with arbitrarily varying aspect ratio.

Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, §§4.1, 4.3–4.4, equations (36)–(39), (41), and Proposition 15, [arXiv:2602.07563](https://arxiv.org/abs/2602.07563). The independent all-rectangles cumulant argument in this research record uses the same published factor comparison.
