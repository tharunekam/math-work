# A mixed sparse half for the exterior-heavy Vega graph

Write $a=w(p_0)$, $b=w(p_1)$, and $u=(1/2-a-b)/6$. Take the full weights at $p_0,p_1$, take $u$ at $t_1,t_2,t_4,t_5,t_6,t_7$, and take zero elsewhere. The weights sum to one half. They respect the vertex capacities whenever $a+b≤1/2$ and all six exterior capacities are at least $u$.

Neither pentagon vertex has a neighbor in the selected exterior support. The seven exterior edges are 12, 45, 26, 46, 17, 57, and 67 in the original exterior indices. The ordered energy is $Q=14u^2$. When $a+b≥9/50$, we have $0≤u≤4/75$ and $25Q≤224/225<1$. The resulting linear inequalities describe an explicit region where H1 holds.

At $w(p_i)=1/10$ and $w(t_j)=1/16$, the formula gives $u=1/20$ and $Q=7/200$. This weight satisfies the original symmetry and density hypotheses. The heaviest independent set has mass $31/80$, the full graph has ordered energy $209/640$, and the pentagon mass equals one half. A half using only exterior vertices must take all eight weights in full and has energy $13/128$.

An exhaustive search also tests the larger family obtained by saturating any independent core $I$ and taking equal amounts on a set $J$ disjoint from and nonadjacent to $I$. There are 11,034 templates with an edge in $J$. When $J$ is independent, the strict independent-set mass bound rules out a half on $I∪J$. For the normalized weights proportional to (4,14,8,4,11,12,9,7,10,4,5,8,6), every template fails either a capacity or energy bound. A different endpoint witness attains $49/1734$ at those weights.

The search uses integer weights of total $T$. For $d=T-2w(I)$, $k=|J|$, and $e=|E(J)|$, feasibility and energy are equivalent to $0≤d≤2k$ times the minimum capacity in $J$ and $25ed^2≤2T^2k^2$. The companion script tests these inequalities exactly.
