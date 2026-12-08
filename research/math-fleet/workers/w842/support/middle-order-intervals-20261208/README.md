# Exact-color avoidance on 96 intermediate triangular orders

Let $T(j)=j(j-1)/2$. For every row $(k,r,a,b)$ of [the order table](orders.json), every integer $T(k-1)\le m<T(k)$ with $m\le T(k+1)-2(r-1)+1$ admits, for every $c>m$, an exact $c$-edge-coloring of the countably infinite clique with no infinite induced clique using exactly $m$ colors. The 96 orders are the odd integers from 74 through 361 not divisible by three. The new endpoints add 5,618 target values relative to the two- and three-pair intervals alone. Other known constructions can overlap these targets.

Use the [two-pair construction](../balanced-low-targets/TRIANGULAR-INTERVALS.md) and its triangular-offset cases. We may take $m\ge m_0=T(k-1)+4$. Set $R=60$ when $m_0\ge27591$, $R=40$ when $14303\le m_0<27591$, and $R=25$ otherwise. The [ratio table](../../paired/large-target-sieve/affine-strip/RATIO-ENVELOPE.md) and [ratio-25 certificate](../../paired/large-target-sieve/affine-strip/TWENTY-FIVE.md) cover $c\le Rm$.

For $c>Rm$, choose $h=2$ or $3$ so that $m-h$ differs from $T(k)$ in parity. Let $n$ be the first order with $T(n)+h\ge c$ and $T(n)+h\equiv c\bmod2$. Put $q=\lfloor n/4\rfloor$. We need $e=(T(n)+h-c)/2\le6q$ compatible four-role supports. Since $T(n)\ge Rm_0-2$, we have $q\ge Q$, where $Q$ is the floor of one quarter of the first order with $T(n)\ge Rm_0-2$.

In each role independently permute $M=6q+74$ slots, with seven slots on 74 labels and six on the other $q-74$. The agreement probability in one role is at most $6/(M-1)$. Thus the expected number of conflicts between the two recolored opposite edge pairs is at most $72M/(M-1)<73$. Write $S=k+1$. It suffices to have expected number of $r$-sets occupying at most $S$ labels across the four roles below one. Deleting one position from each surviving conflict or dense set then leaves at least $M-73\ge6q$ usable positions.

Put $x=a/b$, $B_i=(1+x)^i-1$, $Y=S/((4Q-S)B_6)$, $y=YQ/q$, $Z_i=1+yB_i$, and $V_0=6xQY/(1+YB_7)^2$. The [four-role Fourier coefficient estimate](https://github.com/tharunekam/math-work/blob/a6d648c7ae680c9c6db188e21a5db7b6641d61ef/research/math-fleet/workers/w842/support/ratio100-mixed-intervals-20261208/README.md) bounds the tilted coefficient in each role by its positive evaluation divided by $x^r\sqrt{2V_0}$. Indeed its variance proxy is at least $6xyq/Z_7^2\ge V_0$. The expected dense count is at most
$$
E(q)=\frac{Z_6^{4q}(Z_7/Z_6)^{296}}
 {4V_0^2 x^{4r}y^S\binom{6q+74}{r}^3}.
$$
Treat the binomial as a falling product. The ratio $Z_7/Z_6$ is decreasing in $q$. The derivative of $q\log(1+y B_6)$ is at most $(yB_6)^2/2$. The logarithmic derivative of the binomial is at least $1/(q+74/6)$ per factor. Therefore $E$ is decreasing if $S+2Q(YB_6)^2<3rQ/(Q+74/6)$. The left-hand side only decreases, and the right-hand side only increases, upon replacing $Q,Y$ by $q,y$. The [integer verifier](verify.py) checks this inequality, $Q\ge74$, $0<Y\le1$, and $E(Q)<1$ for every row by exact cross-multiplication.

Keep any $e$ surviving positions. With every attachment color present, the internal palette on $j$ anchors has size $T(j)-2d$, where $d$ counts complete retained supports. Orders through $k-1$ fall below $m-h$, order $k$ misses by parity, and $S$ anchors have at least $T(S)-2(r-1)>m-h$ colors. Every larger selection contains such an $S$-set. Missing an attachment color removes a role, leaving a triangular internal palette and only smaller shifts as in the original two-pair construction. All anchors together give exactly $c$ colors.
