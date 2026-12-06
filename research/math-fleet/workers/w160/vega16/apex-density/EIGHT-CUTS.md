# Eight balanced cuts near the minimum-density weights

For the original 16-vertex Vega graph, every probability vector at total variation distance at most $3/35$ from

$$p=(2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4)/30$$

has complementary halves with combined ordered edge energy strictly below $2/25$. This holds for all nonnegative normalized capacities in the stated ball. With the registered strict independent-set condition it gives

$Q(w)>37/150+1/14700$

for every weight satisfying the registered strict paired-energy premise. The second inequality also uses the $1/27$ stability inequality. The vertex order, graph, ordered edge convention and extremal rounding follow the original W160 Vega16 work. [Stability proof](STABILITY-27.md)

## Transporting the cuts

Write $u=30p$. Each cut selects the union of one member of each of three pairs of sets,

$$\{\{0,1\},\{4,5\}\},\qquad \{\{6,7\},\{2,3,10,13\}\},\qquad \{\{14\},\{15\}\}.$$

Each side has mass $15/30$. On each cut the two ordered edge numerators sum to 34 on denominator 900. Let $s_{ik}$ be the fraction of these eight cuts on which $i,k$ lie on the same side.

For target capacities $w$, let $D=\tfrac12\sum_i|p_i-w_i|$. If $D>0$, transfer

$$T_{ij}=(p_i-w_i)_+(w_j-p_j)_+/D$$

from each surplus $i$ to each deficit $j$. The transfers have total mass $D$, with the stipulated row and column sums. On each cut move $T_{ij}$ on the side of the original $i$. This preserves each half's mass and gives nonnegative complementary halves under $w$. No vertex is both a surplus and a deficit.

For $a=(i,j)$ and $b=(k,h)$, with $A$ the original adjacency matrix, put

$$\alpha_a=2\sum_k p_k s_{ik}(A_{jk}-A_{ik}),\qquad \beta_{ab}=s_{ik}(A_{jh}-A_{jk}-A_{ih}+A_{ik}).$$

Expanding the two ordered quadratic forms and averaging the eight cuts gives the exact increase

$$\sum_a T_a\alpha_a+\sum_{a,b}T_aT_b\beta_{ab}.$$

At least one transported cut has no more than this average increase, since the combined starting energy is the same on every cut.

## A finite inequality for four transfers

Normalize $\pi_a=T_a/D$. Write $L=\mathbb E_{a\sim\pi}\alpha_a$ and $B=\mathbb E_{a,b\sim\pi}\beta_{ab}$ under independent draws. The increase at $d=D$ is $dL+d^2B$. Fix $\pi$ for the coefficient estimate. Its support uses compatible arcs, meaning $i\ne h$ and $j\ne k$ for every $a=(i,j)$ and $b=(k,h)$ in the support. The same arc may be drawn more than once.

The checker uses integers $L_a=240\alpha_a$ and $H_{ab}=8\beta_{ab}$. At $d_0=1/12$ put

$$M_{ab}=1216-5(L_a+L_b)-25H_{ab}=28800\left[\frac{19}{450}-d_0\frac{\alpha_a+\alpha_b}{2}-d_0^2\beta_{ab}\right].$$

There are 180 possible arcs, 28,572 compatible ordered pairs and 22,213,710 compatible unordered quadruples with repetitions. Across all such quadruples, the minimum sum of the six pair entries is 236. Take four independent draws from $\pi$. Their expected score is $6\mathbb E M_{ab}$, hence $d_0L+d_0^2B<19/450$. The checker also gives $\max_a\alpha_a=1/2$.

For $s=d/d_0$ in $[0,1]$ write

$$dL+d^2B=(1-s)^2\cdot0+2s(1-s)(d_0L/2)+s^2(d_0L+d_0^2B).$$

All three values in this convex combination are strictly below $19/450$, since $d_0L/2\le1/48$. Consequently one cut has combined energy below $34/900+19/450=2/25$. At $D=0$ an original cut suffices. The original W160 two-coordinate rounding reaches an admissible filled set plus a pivot with no higher paired energy.

## The sharper radius from the same four draws

For each compatible quadruple record $(H,L')$, the sum of its six $H_{ab}$ values and the sum of its four $L_a$ values. Across the same enumeration the upper-right undominated pairs are

$$(40,192),(36,256),(32,312),(24,360),(20,408),(16,424),(12,448),(8,456),(4,464),(-8,480).$$

At any fixed $d\ge0$ the expected value of $dL'/960+d^2H/48$ under four independent draws is $dL+d^2 B$. At $d_1=3/35$ the maximum of this expression on the ten profiles is attained at $(4,464)$ and is $29/700+3/4900$. Its slack below $19/450$ is $2/11025$. The same interpolation argument applies on $[0,d_1]$ because $d_1L/2\le3/140<19/450$. Thus every target at TV distance at most $3/35$ admits a complementary pair with combined cost strictly below $2/25$.

A weight satisfying the strict registered pair condition must have $D>3/35$. Cauchy–Schwarz on 16 coordinates gives $D\le2\|w-p\|_2$. The sharp density certificate gives $Q(w)\ge37/150+\|w-p\|_2^2/27$. Combining the two proves the stated strict density bound, since $(3/35)^2/108=1/14700$.

Run the accompanying Node.js checker to recompute the eight full cut energies, the entire pair coefficient table, and the minimum four-arc score from the original adjacency rule. An independent computation derived the coefficients by first and second differences of ordered energy, counted all 22,213,710 allowed quadruples, and obtained the same minimum, attained 32 times. The transport argument and integer calculations have been independently reviewed. Lean verification of this strengthened radius remains open. [Exact checker](check-eight-cuts.mjs)
