# A necessary density of positive differences

Write $A_{<}(x)=|A\cap[0,x)|$. Let $D_A(h)$ count the integers $1\le d<h$ which occur as $b-a$ for some $a<b$ in a Sidon set $A\subseteq\mathbb N$. All logarithms are natural.

Suppose $c>0$ and $A_{<}(x)\ge c\sqrt{x/\log x}$ for all sufficiently large integers $x$. Then

$$
\liminf_{h\to\infty}\frac{D_A(h)}h\ \ge\ \frac{c^2}{16\log 4}.
$$

Consequently Erdős 1191(i) holds for every infinite Sidon set whose positive difference set has lower asymptotic density zero. The remaining case allows positive lower difference density. The asymptotic passage below is a paper proof.

## A finite bound

Partition $[0,h4^R)$ into $4^R$ half-open blocks of $h$ integers. Write $b_j$ for the population of block $j$ and $B=\sum_j b_j$ for the total population. Take $C_0=\{0\}$ and $C_r=[4^{r-1},4^r)\cap\mathbb N$ for $1\le r\le R$. Set

$$
w_r=2^{-r}\sum_{j\in C_r}b_j,\qquad P_r=2^{-r}A_{<}(4^rh).
$$

Since $P_0=w_0$ and $P_{r+1}=w_{r+1}+P_r/2$, summation yields

$$
\sum_{r=0}^R P_r+P_R=2\sum_{r=0}^R w_r.
$$

Suppose $P_r\ge L\ge0$ at every scale. Summing $(w_r-L/2)^2\ge0$ and using the identity gives $(R+1)L^2\le4\sum_r w_r^2$. By Cauchy–Schwarz and $|C_r|\le4^r$, each $w_r^2\le\sum_{j\in C_r} b_j^2$.

Each ordered pair of unequal marks in the same block has absolute difference less than $h$. In a Sidon set a positive difference determines its increasing pair uniquely. It can therefore occur in at most two ordered pairs across all blocks. Each mark contributes one diagonal pair. Consequently $\sum_j b_j^2\le B+2D_A(h)$, which gives

$$
8D_A(h)\ \ge\ (R+1)L^2-4B.
$$

## Passage to lower asymptotic density

Fix $0<\alpha<1$ and set $R=\lfloor\alpha\log h/\log 4\rfloor$. For sufficiently large $h$ every endpoint $4^rh$ is in the hypothesized range. Since $h4^r\le h^{1+\alpha}$, each $P_r$ is at least $L=c\sqrt{h/((1+\alpha)\log h)}$. Also $R+1\ge\alpha\log h/\log 4$.

The $B$ marks below $h4^R$ have $B(B-1)/2$ distinct positive differences in $[1,h4^R)$. Hence $B\le1+\sqrt{2h4^R}\le1+\sqrt 2\,h^{(1+\alpha)/2}=o(h)$. Divide the finite bound by $8h$ and take the lower limit to obtain $c^2\alpha/(8(1+\alpha)\log4)$. Letting $\alpha$ increase to 1 proves the claimed coefficient.

The counting functions with upper endpoints $<x$ and $\le x$ differ by at most one at integer arguments. Their normalized difference tends to zero. The same conclusion holds for real $x$ because the integer counting function is constant between consecutive integers and the normalizing factor varies by a ratio tending to one.

## Relation to existing results

The partition into short equal-width blocks is part of the classical proof of Erdős's finite upper bound for the critical lower limit. The estimate here retains the number of differences that actually occur. Cilleruelo and Nathanson showed that an arbitrary Sidon counting function can be preserved, up to dilation by three and a slowly growing additive loss, in a perfect difference set. Thus a counterexample at the critical density could in particular have every positive difference represented. Information about the positions of the pairs is needed to treat that case.

[Classical block argument, Theorem 2.5](https://www.renyi.hu/~balog/ACcourse/LectureNotes.pdf#page=15) · [Cilleruelo and Nathanson, Theorem 1.1](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf#page=2)
