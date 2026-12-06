# Empty-square price on ordered coordinate restrictions

Give the $m$ coordinates of the cube an order and fix a base vertex, identified with zero. An ordered count profile is a binary array $A_{a,b}$ for $a,b\ge0$, $a+b\le m-1$. Its edge in direction $i$ at $x$ has indicator $A_{a,b}$, where $a$ and $b$ count the ones strictly before and strictly after $i$. This rule gives the same indicator at both endpoints. The same array is used for each marked direction. The more general axis-dependent functions in `ordered_weight_profiles.md` obey a separate density estimate. Let $p$ be the fraction of host edges retained, $v$ the fraction of geometric squares with zero retained edges, and $f$ the fraction with all four retained.

For $m\ge2$, every ordered count profile satisfies

$$
2p+v\ \le\ 1+\alpha_m+\sqrt{(1+\alpha_m)f},
\qquad \alpha_m=\frac{2(1-2^{1-m})}{m-1}.                                      \tag{1}
$$

In particular an ordered square-free graph pays a fixed positive price for its empty squares. If its density tends to one half, its vacancy tends to zero.

## A cut between two adjacent count levels

Select a uniform geometric square. Conditional on there being $t$ ones off its two moving coordinates, the relative order of the $t$ ones and the two marked positions is uniform among all $\binom{t+2}{2}$ choices. With $i<j$, let $k$ be the number of those ones before $i$ and $l$ the number before $j$. The ordered pairs $0\le k\le l\le t$ are equiprobable. Write $u_k=A_{k,t-k}$ and $w_k=A_{k,t+1-k}$ for the two adjacent levels, of lengths $t+1$ and $t+2$. The four edge indicators on this square are $u_k,w_k,u_l,w_{l+1}$.

Form $L=\{k:u_kw_k=1\}$ and $R=\{l:u_lw_{l+1}=1\}$. For a cut $-1\le c\le t$, let
$$
B_c=|L\cap[0,c]|+|R\cap(c,t]|.
$$
Take a minimizing cut with value $B$. The number $I$ of full square rank pairs is $\#\{(k,l)\in L\times R:k\le l\}$. In particular $B(B+1)/2\le I$. Indeed $B\le|L|$, using $c=t$. Just before the $j$th element of $L$, at least $B-j+1$ elements of $R$ remain. Sum over $1\le j\le B$.

Match $u_k$ to $w_k$ if $k\le c$ and to $w_{k+1}$ otherwise. Precisely $w_{c+1}$ is unused. There are $B$ matched pairs with two ones. The number of matched pairs with two zeros is therefore
$$
h=t+1-|u|-|w|+w_{c+1}+B,
$$
where the absolute-value bars on strings denote their numbers of ones. If an empty square has $k\le c$, then $k$ is a left matched pair of zeros. Otherwise $l\ge k>c$ is a right matched pair of zeros. Write $N=t+1$, let $N_L,N_R$ be the segment lengths, and let $h_L,h_R$ count their respective matched zero pairs. Denote the unused bit by $w_*=w_{c+1}$. For a fixed left zero pair $k$ and $k\le l\le c$, an empty square asks that $u_l+w_{l+1}=0$. On $[k,c]$, the number of right pairs with zero sum minus the number with sum two is
$$
\sum_{l=k}^c(1-u_l-w_{l+1})
=\sum_{l=k}^c(1-u_l-w_l)-w_*,
$$
because $w_k=0$. Thus the number with sum zero is at most half the interval length plus half its number of left matched zeros, minus $w_*/2$. Summing over the left zero indices gives at most $h_L(N_L+1-w_*)/2$ empty pairs with both indices on the left. Indeed the interval lengths sum to at most $h_L N_L-\binom{h_L}{2}$ and the zero counts sum to $\binom{h_L+1}{2}$. On the right, reverse the calculation on $[c+1,l]$ for each right zero $l$, using $w_{l+1}=0$. This bounds the right total by $h_R(N_R+1-w_*)/2$. The cross total is exactly $h_L h_R$. Since $2h_Lh_R\le h_LN_R+h_RN_L$, the total empty rank pairs are at most $h(N+1-w_*)/2$. In particular $v_t\le h/N$.

Put $p_t=|u|/N$ and $p_{t+1}=|w|/(N+1)$. Conditional on $t$, a uniform edge of the sampled square is retained with probability $(p_t+p_{t+1})/2$. The lower-bit indicators at the two marked positions are uniform in aggregate over $u$, and the upper-bit indicators are uniform in aggregate over $w$. Every cube edge belongs to exactly $m-1$ squares. Thus these conditional means average to $p$ under $t\sim\mathrm{Bin}(m-2,1/2)$. The identity for $h$ yields
$$
p_t+p_{t+1}+v_t\le1+(w_*-p_{t+1}+B)/N.
$$
Here $\mathbb E(1/N)=\alpha_m$ by the binomial theorem. Writing $f_t=I/\binom{N+1}{2}$, we have $B/N\le\sqrt{(1+1/N)f_t}$. Cauchy–Schwarz and $\mathbb E f_t=f$ give (1).

## Prescribed windows of Hamming layers

The bound before averaging also controls individual adjacent layers. For any law $\pi$ on $0,\ldots,m-2$, put $a_\pi=\mathbb E_\pi[1/(t+1)]$ and write $\pi^+$ for its shift by one, extending both laws by zero. Under $\pi$, the expected vacancy refers to the uniform square conditional on exactly $t$ ones outside its marked pair. The density $p_t$ refers to the uniform host edge conditional on exactly $t$ ones off its marked direction. Then
$$
2\mathbb E_\pi p_t+\mathbb E_\pi v_t
\le1+a_\pi+\sqrt{(1+a_\pi)\mathbb E_\pi f_t}
+\|\pi-\pi^+\|_{\mathrm{TV}} .
$$
Indeed the finite cut estimate averages with any weights, and replacing $\mathbb E p_{t+1}$ by $\mathbb E p_t$ costs at most the displayed total variation. For a uniform interval $r,\ldots,r+w-1\le m-2$, the two additive errors in a square-free profile are at most $1/(r+1)+1/w$. Thus density at least $1/2-o(1)$ throughout the interval on average forces vanishing average vacancy whenever $r,w\to\infty$. The conclusion holds for intervals chosen independently of the binomial weight of those layers.

## All points of the limiting boundary

For any $0\le q\le1$, take $A_{k,t-k}=1$ exactly when $k$ is even and $k\le q(t+1)$. This is a subgraph of the triangular parity graph retaining direction $i$ precisely when the number of ones before $i$ is even. On an $ij$ square with $i<j$, row $j$ flips across $i$ and row $i$ is constant across $j$. Every template in this construction is square-free.

To compute its limit, compare with the graph that retains the triangular parity rule solely in the first $\lfloor qm\rfloor$ directions. For a uniform marked axis $i$ and a uniform string on its other bits, $k/m-(i-1)/(2m)$ and $t/m-1/2$ converge to zero in probability by the binomial variance bound. Consequently the two cutoffs disagree on a fraction tending to zero of all host edges: away from an arbitrarily small interval around $i/m=q$ the two comparisons agree with probability tending to one. The prefix graph has density tending to $q/2$. Its squares with both axes in the prefix are odd, those with both outside are empty, and a mixed square is empty with probability $1/2$ apart from the exceptional first axis. Its vacancy tends to $(1-q)^2+q(1-q)=1-q$. Changing $o(1)$ of the edges changes vacancy by $o(1)$. Thus every point $2p+v=1$, $0\le p\le1/2$, is attained in the limit by exact ordered profiles. This proves sharpness of the vacancy coefficient also at positive edge density.

## Approximate profiles and Ramsey restrictions

If a square-free graph $H$ on this cube differs on a fraction $\eta$ of host edges from an ordered count profile, the profile has $f\le4\eta$, its vacancy differs from the vacancy of $H$ by at most $4\eta$, and its density differs by at most $\eta$. Thus
$$
2p(H)+v(H)\ \le\ 1+\alpha_m+6\eta+2\sqrt{(1+\alpha_m)\eta}. \tag{2}
$$
The argument allows any chosen coordinate order and any base vertex.

Every square-free graph has exact ordered count restrictions of arbitrarily large fixed dimensions when the ambient dimension is sufficiently large. More precisely, for each $m$ there is a finite $R_m$ such that every fixed root in every $Q_n$, $n\ge R_m$, admits one through that root. To see this, for each $1\le h\le m$ color the $h$-subsets of axes by their $h$ bits: in increasing axis order, record whether an edge in the distinguished axis is retained when the other $h-1$ axes in the subset have been flipped from the root. Iterated finite Ramsey gives an $m$-set homogeneous in every arity. On its rooted subcube the color bit depends only on the total number of flipped axes other than the marker and on the marker's position among them, which is exactly the two-count rule. Double counting over the $R_m$-sets gives at least a $1/\binom{R_m}{m}$ fraction of such $m$-sets at each root.

The density of the selected restrictions can drop. Formula (1) supplies a vacancy-sparse witness along any growing sequence of these restrictions whose densities are at least $1/2-o(1)$. To discharge the cofinal obligation, the restriction must also retain density arbitrarily close to the ambient extremal density. Existence of this joint near-extremal, vacancy-sparse witness remains open.

Run `node ordered_vacancy_price.js` and compare stdout with `ordered_vacancy_price.json`. The replay tests both counts directly on cube edges and faces, exhausts all ordered binary profiles through dimension five, and compares every square-free three-cube with its nearest ordered profile in the fixed order.
