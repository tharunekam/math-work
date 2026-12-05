# Quantitative gap tails in every cubically bounded finite B₃ row

Let $0=a_1<a_2<\cdots<a_k$ be a finite integer $B_3$ row with repetitions allowed and $a_i\le D i^3$. Write $g_i=a_{i+1}-a_i$. For every fixed $D>0$ and $\alpha>0$, there exists $\varepsilon(D,\alpha)>0$ such that for all sufficiently large $k$ some dyadic rank block satisfies

$$
 \frac1m\sum_{m/2\le i<2m}\exp(\alpha g_i/m^2)\ \ge\ k^{\varepsilon(D,\alpha)},
 \qquad 8 k^{1/3}\le m\le k^{5/12}/4.
$$

The block may be chosen with $a_{2m}\ge2a_m$. Its mean normalized gap is at most $8D$. The conclusion rules out uniform exponential gap tails for a putative cubically bounded infinite row. The proof also gives a lower bound on the total length of large gaps in a positive proportion of the dyadic blocks. It refines the signed crossing argument in `FiniteNormalizedGapGrowth.md` by counting the pair sums in each preceding cell that has too few row elements.

## A finite weighted inequality

Set $H=k$, $D'=\max(1,D)$, $C_0=4(D')^{1/3}$ and $A=32C_0$. Use dyadic $m$ in the range above and call $m$ good when $a_{2m}\ge2a_m$. The elementary triple count $\binom{i+2}{3}\le3a_i+1$ gives $a_i\ge i^3/18$ for $i\ge2$. In particular $a_{m/2}>2H$.

For each good block choose any real threshold $t_m\ge1$ with $t_m m^2\le H/4$. Define
$$
 S_m(t)=\sum_{m/2\le i<2m,\ g_i>tm^2}g_i.
$$
Then
$$
 \sum_{\substack{m\mathrm{\ good}\\S_m(t_m)\le m^2 H^{1/3}/A}}\frac1{t_m}\ \le\ 128.\tag{1}
$$

Take all $s=a_i+a_j$ for $m/2<i\le j\le m$. There are at least $m^2/8$ distinct sums, by padding equal pair sums by an anchor. In any half-open cell $I_b=[bH,(b+1)H)$ the number of those sums is at most $C_0 H^{2/3}$. Indeed, use all anchors $u=a_l\in[0,H]$, at least $\lfloor(H/D')^{1/3}\rfloor\ge (H/D')^{1/3}/2$ of them for sufficiently large $H$. The sums $s+u$ are distinct, since the anchor is smaller than both pair entries and the three-sum determines the entire unordered triple. The integer range has capacity at most $2H$.

For $s\in I_b$, the preceding cell $I_{b-1}$ is contained between $a_{m/2}$ and $a_{2m}$, and its whole length is above $a_j$. This follows from $s-2H>a_j$ and $s\le2a_m\le a_{2m}$. If this preceding cell contains fewer than $H/(4t_m m^2)$ row elements, the portions of all gaps of length at most $t_m m^2$ inside it have total length at most $(H/(4t_m m^2)+1)t_m m^2\le H/2$. Hence at least $H/2$ length comes from gaps counted by $S_m(t_m)$. Preceding cells for different $b$ are disjoint, so at most $2S_m(t_m)/H$ occupied pair-sum cells can have such a deficient predecessor. By the per-cell occupancy bound, at most $2C_0 S_m(t_m)H^{-1/3}$ pairs belong to them. For every summand of (1), this is at most $m^2/16$.

The remaining $m^2/16$ or more pairs each have at least $H/(4t_m m^2)$ choices of $a_l$ in the preceding cell. They give at least $H/(64t_m)$ distinct positive signed integers $s-a_l<2H$. The negative entry is larger than both positive entries. Moving two negative entries across an equality and applying $B_3$ recovers the negative value and the sorted positive pair. Disjoint dyadic pair-index bands distinguish all blocks. All values fit in a common interval of capacity $2H$, proving (1).

## Heavy long-gap mass at logarithmic thresholds

Every $Q=1+\lceil\log_4(18D')\rceil$ consecutive block indices have a good one. Otherwise multiplying their ratios would give $a_{2^Qm}<2^Q a_m$, whereas the upper and lower cubic comparisons give $a_{2^Qm}/a_m\ge8^Q/(18D')$. Thus the number $L$ of good blocks is at least $c_D\log k$.

Take the common threshold $t=L/256$. It is admissible for large $k$, since $m^2\le k^{5/6}/16$ and $L=O(\log k)$. By (1), at least $L/2$ good blocks satisfy
$$
 \sum_{m/2\le i<2m,\ g_i>(L/256)m^2}g_i>\frac{m^2 k^{1/3}}{A}.\tag{2}
$$
If additionally $g_i\le B i^2\log k$ throughout these windows, every such block contains at least $k^{1/3}/(4AB\log k)$ different gaps exceeding $(L/256)m^2$. Each index belongs to only a bounded number of these dyadic windows. Across the row there are therefore $\gg_{D,B} k^{1/3}$ different gaps with $g_i/i^2\gg_D\log k$. Without that extra upper bound, (2) gives the unconditional total-length statement.

## Every positive exponential moment grows at least polynomially

Index the permitted blocks as $m_j=m_0 2^j$ for $0\le j\le J$. Then $m_0<16H^{1/3}$ and $J\ge c\log H$ for large $H$. Let $M$ be the largest of the claimed block exponential moments over good blocks only. Put $B_\alpha=\max(1,2/\alpha)$. The inequality $x e^{-\alpha x/2}\le B_\alpha$ for $x\ge0$ gives
$$
 S_m(t)\le B_\alpha M m^3 e^{-\alpha t/2}.
$$
If $M\ge H$ the conclusion holds already. Otherwise take
$$
 t_j=1+\frac{2}{\alpha}\log(16A B_\alpha M 2^j)=t_*+b j,\qquad
 b=2\log(2)/\alpha .
$$
These thresholds satisfy the size condition for large $H$, because they are $O_{D,\alpha}(\log H)$. The tail inequality and $m_j<16H^{1/3}2^j$ give $S_{m_j}(t_j)\le m_j^2 H^{1/3}/A$ on every good block. Thus (1) applies to all of them.

With $n=\lfloor(J+1)/Q\rfloor$, use a good index in each of the first $n$ consecutive groups of length $Q$. Since $1/t_j$ decreases,
$$
 128\ge\sum_{r=1}^n\frac1{t_*+b Qr}
 \ge\frac1{bQ}\log\frac{t_*+bQ(n+1)}{t_*+bQ}.
$$
It follows that $t_*\ge bQn/(e^{128bQ}-1)-bQ$. Substituting its definition yields $\log M\ge c_{D,\alpha}\log H-O_{D,\alpha}(1)$, with $c_{D,\alpha}>0$. Shrinking that constant proves the stated polynomial inequality. The unrestricted growth of $\max_i a_i/i^3$ remains open.
