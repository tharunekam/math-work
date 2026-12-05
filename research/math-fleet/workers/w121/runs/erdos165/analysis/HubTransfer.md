# High minimum degree preserves the global infimum of the maximum-to-mean ratio

For every fixed activity $x>0$ and degree cutoff $D$, the infimum of $\alpha(G)/m_G(x)$ over finite nonempty triangle-free graphs is unchanged if $G$ must be connected and have minimum degree at least $D$. Here $m_G(x)$ is the mean size of an independent set drawn with weight $x^{|I|}$. In particular a minimum-degree hypothesis alone cannot make the ratio tend uniformly to two at $x=1$.

The failure of that conjecture was previously established. Davies, Jenssen, Perkins and Roberts state the minimum-degree conjecture in Section 5 and derive a conditional Ramsey implication. Zheng, Zhang, Avigad, Tetali and Welleck refuted it with regular Cartesian products; their Appendix C.3 gives limiting ratios $24/13$ and $32/19$. Their Remark C.3.8 also gives a finite inclusion–exclusion computation for the Cartesian product of an arbitrary base with a complete bipartite graph. The construction below is generally irregular and preserves the limiting occupancy statistics of each fixed base at each fixed activity. A search of those sources and targeted literature queries found no statement of this transfer there. No priority claim is made. [Davies et al., Section 5](https://arxiv.org/pdf/1606.01043) · [Zheng et al., Appendix C.3](https://arxiv.org/pdf/2608.16977).

## Construction and exact formulas

Start with any finite nonempty graph $H$ on $h$ vertices and take $N$ disjoint copies. For every base vertex $v$, add a set of $d$ new vertices. Each of those vertices is adjacent to the copy of $v$ in every one of the $N$ copies. Add no further edges. Call the resulting graph $L$.

New vertices have degree $N$. A copy of $v$ has degree $d+\deg_H(v)$. The neighborhood of each new vertex is independent, so $L$ is triangle-free when $H$ is. It is connected if $H$ is connected and $N,d\ge1$.

Let $Z_G(x)=\sum_{I\text{ independent}}x^{|I|}$. Conditioning on the set $S$ of types for which at least one new vertex is occupied gives the exact independence polynomial
$$
 Z_L(x)=\sum_{S\subseteq V(H)}((1+x)^d-1)^{|S|}Z_{H-S}(x)^N. \tag{1}
$$
Each occupied type contributes a nonempty subset of its $d$ new vertices. The old configurations in the $N$ copies may then be chosen independently in $H-S$.

The exact maximum is
$$ \alpha(L)=dh+\max(N-d,0)\,\alpha(H). \tag{2} $$
For given $S$, put $b=\alpha(H-S)$. The largest possible size is $d|S|+Nb\le dh+(N-d)b$. When $N\ge d$, choose $S$ as the complement of a largest independent set in $H$. When $N\le d$, take all new vertices.

For the one-edge base, (1) simplifies to
$$Z_L(x)=(1+2x)^N+2((1+x)^d-1)(1+x)^N+((1+x)^d-1)^2.$$
If $N=4d$ and $x=1$, the ratio of weights of configurations with any new vertex occupied to the all-old weight is at most $2(32/81)^d+(4/81)^d$. Thus $m_L(1)=(8/3)d+o(d)$ and $\alpha(L)=5d$. The ratio tends to $15/8<2$ even for these bipartite graphs with maximum-to-minimum degree ratio tending to four. Taking $N=d^2$ instead gives limit $3/2$.

## Transfer at fixed activity

Fix $H,x$ and let $z=Z_H(x)$ and $q=\max_{v} Z_{H-v}(x)/z<1$. Strictness follows since the singleton $\{v\}$ has positive weight. Conditional on occupying no new vertex, the configurations in the old copies have exactly the law of $N$ independent hard-core samples on $H$. From (1), the probability $P$ of occupying any new vertex satisfies
$$ P\le ((1+x)^{dh}-1)q^N. $$
The term with $S=\varnothing$ has weight $z^N$ and bounds the denominator below. For nonempty $S$ use $Z_{H-S}/z\le q$ and sum the weights of all nonempty choices of new vertices.

Consequently $|m_L(x)-Nm_H(x)|\le h(N+d)P$. For $N=d^2$ this is exponentially small in $N$ as $d\to\infty$. Equation (2) then gives
$$ \frac{\alpha(L)}{m_L(x)}\longrightarrow \frac{\alpha(H)}{m_H(x)},\qquad \delta(L)\to\infty. $$
The same conclusion holds for a fixed $d\ge D$ as $N\to\infty$, giving a sequence of minimum degree at least $D$. The global infimum cannot increase upon including low-degree graphs. The construction proves the reverse inequality by approximating every base. A disconnected base has $\alpha$ and $m_H$ both equal to the sums over its components, so at least one connected component has ratio no larger than the whole graph. Starting the construction with that component proves the additional connectedness assertion.

This transfer is pointwise in activity. It gives no uniform estimate down to $x=0$ or as $x\to\infty$ and does not refute the different conjecture in which the activity can be chosen small. For a fixed connected base with $\alpha(H)>0$, the lifted independence density tends to $\alpha(H)/h$. These sequences do not approach the Ramsey scaling $n\asymp k^2/\log k$ with independence number below $k$.

## Transferring a verified finite ratio

The Kalbfleisch graph is the circulant on $\mathbb Z/35\mathbb Z$ with edge differences $\pm1,\pm7,\pm11,\pm16$. Davies et al. report its ratio at activity one. The companion script independently recovers the full independence polynomial by vertex deletion. The counts by size give
$$
1+35x+455x^2+2905x^3+10150x^4+20265x^5+22995x^6+13760x^7+3360x^8.
$$
It gives 73,926 independent sets and 412,755 occupied vertices counted with multiplicity. Thus $\alpha=8$ and $\alpha/m(1)=197136/137585\approx1.43283$. Equations (1)–(2) transfer this precise upper bound on the high-minimum-degree infimum. The smaller number than the regular-product examples comes from an irregular family. [Graph construction and distances, p. 15](https://www.cs.rit.edu/~spr/PUBL/ber12.pdf) · [Original reported ratio, Section 5](https://arxiv.org/pdf/1606.01043).

The [verification script](verify_hub_lift.py) tested (1) by exact polynomial interpolation, (2) by taking the maximum observed size, and the probability bound at three rational activities for 375 base/parameter triples. It verified triangle-freeness and independently enumerated the 35-vertex polynomial. The companion [Lean proof](HubLiftMaximum.lean) establishes equation (2) for the sizes of all configurations in this finite layer representation, including empty and unequal layer counts. Direct replay of source commit `e1f6a71c35613ae677e05899c23cac2454f0284c` on the pinned toolchain exited zero. The theorem `W121.HubLift.lift_maximum` depends on `propext`, `Classical.choice`, and `Quot.sound`. Equation (1) and the limiting transfer have the paper proofs above. No verified root theorem or external submission accompanies this checkpoint.
