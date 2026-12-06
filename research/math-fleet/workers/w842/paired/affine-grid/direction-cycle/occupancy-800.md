# An 800m sufficient far bound for large m

For m≥8,378,372 and c≥800m there is an exact c-edge-coloring of the countably infinite complete graph with no infinite induced complete subgraph using exactly m colors. The local support estimate below improves the anchor requirement in the [balanced four-role construction](quantitative-1500.md) from q≥9S to q≥7S when S≥4096.

## Counting the occupied labels

Let r=ceil(S/2), t=q/S≥7, and take M=6q+floor(q/6)≤dq positions, with d=37/6. In each of four independent roles, randomly permute seven copies of each of q labels and take the labels in these positions. A dense tuple is a choice of r positions whose four sets of occupied labels have combined size at most S. We count the actually occupied labels in each role.

At r fixed positions, the underlying unordered set of slots in one role is uniform among the C(7q,r) possibilities. The polynomial for one label is 1+y((1+x)⁷−1), since a nonempty choice of its slots contributes one occupied label. Raising to q accounts for every slot subset. With A=(1+x)⁷−1, x>0 and 0<y≤1, retaining a prescribed size r has generating weight at most (1+yA)^q/xʳ. Every choice with total occupied size at most S has y-weight at least yˢ across all four roles. The expected number D of dense r-tuples therefore satisfies

    D ≤ C(M,r) y^(−S) (1+yA)^(4q) / [x^(4r) C(7q,r)^4].

Set x=1/3 and y=1/(4tA). These values give y<1 and (1+yA)^(4q)≤exp(S). Bound the numerator binomial by Mʳ/r! and the denominator binomial below by (7q−r)ʳ/r!. Concavity of log gives log(r!)≤∫₁ʳ log(u)du+(log r)/2 by the trapezoid inequality, so r!≤e√r(r/e)ʳ. With R=501/1000 we have r/S≤R. Substitution yields

    D ≤ e³ r^(3/2) (4etA)^S F^r,
    F = d t R³ / [e³ x⁴ (7t−R)^4].

Here F<1, since 7t−R≥6t, d<7 and 7·81/(6⁴·7³)<1. As r≥S/2, it follows that D≤e³r^(3/2) B^(S/2), where

    B = 16 A² d R³ / [e x⁴ (7−R/t)^4 t]
      ≤ 16 A² d R³ / [(27/10) x⁴ (7−R/7)^4 · 7]
      < 49/50.

The last inequality is rational and uses e>27/10. For S≥4096 write n=floor(S/100)≥40. Since (50/49)^50>1+50/49>2, we have B^(S/2)<2^(−n). Also e³r^(3/2)<27S²<270000(n+1)²<2^n. The final inequality holds at n=40 and persists because (n+2)²<2(n+1)². Thus D<1.

A pair of positions agrees in a particular role with probability 6/(7q−1)≤43/(50q). To share a recolored edge the two positions must agree in one role on either side of the four-role bipartition. The expected number of such pairs is at most 2d²(43/50)²<57. Together with D<1 there is a sample with at most 57 obstructions. Delete one position from each obstruction as needed. At least M−57≥6q+5 supports remain. Arbitrary further deletion realizes each smaller support count.

## Passing to infinite colorings

Put T(k)=k(k−1)/2 and let k be the least order with T(k)≥m. Then k≥4095 since m>T(4094). The already proved triangular-plus-one and triangular-plus-two cases have every larger total. Otherwise m≥T(k−1)+3. Choose h∈{1,2} so that x=m−h has parity opposite to T(k). Put S=k+1 and N=28S. For n≥N the construction has q=floor(n/4)≥7S and permits padding by at most three unused vertices. An induced set of s anchors has T(s)−2F internal colors when it contains F retained supports. At s≤k−1 the palette is smaller than x, at s=k it has the wrong parity, and at s=k+1 it is at least T(k+1)−2(r−1)≥T(k)>x. This also excludes x at all larger orders by monotonicity.

Since 800(T(k−1)+3)−392(k+1)²−2 is positive at k=4095, with positive first difference and positive constant second difference, we have T(N−1)+2<800m. For c≥800m choose the least n with T(n)≥c−h of the same parity. Then n≥N. Consecutive orders of a fixed triangular parity are at most three apart, so T(n)−(c−h)≤3n−6. The retained support capacity at least 6q+5 permits exactly half this deficit. The [one- or two-color tail extension](quantitative-bound.md) realizes c in the full graph and avoids m in every infinite subset.

The [exact arithmetic verifier](occupancy-800.mjs) checks the rational bounds and polynomial margins and compares the bivariate generating function with literal slot subsets for four small parameters. Its output is in [occupancy-800.json](occupancy-800.json). This sharpens the estimates for the balanced version of the four-set method of Stacey–Weidl and Ranđelović. [Stacey and Weidl](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, §3](https://arxiv.org/html/2512.04233v1#S3)
