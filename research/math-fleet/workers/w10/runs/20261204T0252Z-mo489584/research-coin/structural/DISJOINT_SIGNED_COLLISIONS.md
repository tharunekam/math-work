# Many disjoint ternary collisions at the forced regular coefficient

This is a handwritten implication of the new period-one rank-three count. Assume \(A(x)=|S\cap[1,x]|\sim Cx^{1/3}\) with \(C=6^{1/3}/\Gamma(4/3)\), global uniqueness of shortest representations, and the one-mate theorem. Then amongst totals at most \(3N\) there are \(\gg N\) unordered pairs of distinct three-coin payments **with disjoint supports** at a common amount. In particular these amounts have rank at most two. A direct unfiltered signed count gives a weaker second-moment statement without disjointness.

## Filtering differences and matched pairs

Put \(A=S\cap[1,N]\), \(M=|A|\), and \(C_w=\{x\in A:w-x\in A\}\) for those \(w\in S\) with \(C_w\ne\varnothing\). These reflection classes are disjoint by the one-mate theorem. Every nonzero difference \(a-c=a'-c'\) with two different ordered realizations in \(A\) forces \(w=a+c'=a'+c\in S\), because two distinct unordered coin pairs pay \(w\). The two realizations are reflections of each other inside \(C_w\). For each such ordered difference keep the realization with its endpoints having the smaller sum. Equivalently, reject \((a,c)\) when both belong to a common \(C_w\) and \(a+c>w\); pairs with zero difference are excluded separately. This filter leaves at most one ordered realization of every nonzero difference. Indeed the two sums \(a+c\) and \(a'+c'\) are distinct and symmetric around \(w\).

Count signed triples \(a+b-c\) with \(a<b\) and \(c\notin\{a,b\}\). Discard also the \(O(M^2)\) triples whose numerators are mates, and those for which either \((a,c)\) or \((b,c)\) fails the ordered-difference filter. If two surviving signed triples have equal value, their associated ordinary triples \(\{a,b,c'\}\) and \(\{a',b',c\}\) are different and disjoint. Equal denominators would give different two-coin payments to the same amount, forcing the numerators to be mates. For unequal denominators, neither denominator can belong to the opposite ordinary triple. A shared numerator would cancel and leave two different retained realizations of the same nonzero difference.

## Loss in the filter

Write \(p_w=|C_w|/M\). In a class of size \(m\), as \(c\) runs over the class the number of \(a\) in the class with \(a+c>w\) ranges from \(0\) to \(m-1\); omitting the diagonal changes at most one choice for each \(c\). Choose \(a,b,c\) independently and uniformly from \(A\) before ordering the numerators. The fraction lost because either numerator fails is therefore
\[
 \sum_w\bigl(p_w^2-p_w^3/3\bigr)+O(1/M).
\]
This follows by summing \(2i/M-i^2/M^2\) over \(0\le i<m\), then dividing by \(M\). Removing repeated choices costs another \(O(1/M)\).

Uniformly in \(w\), we have \(p_w\le K+o(1)\), \(K=2(1-2^{-1/3})\). Pair reflection bounds \(|C_w|\) by twice the number of members between \(w/2\) and \(\min(w,N)\), plus one. Regularity gives \(A(yN)/M=y^{1/3}+o(1)\) uniformly on \(0\le y\le1\), by monotonicity and continuity. For \(w\le N\) maximize \(2[(w/N)^{1/3}-(w/2N)^{1/3}]\) at \(w=N\); for \(w>N\) maximize \(2[1-(w/2N)^{1/3}]\) at \(N\). The function \(P(z)=z^2-z^3/3\) is convex and increasing on \([0,1]\). Since \(\sum p_w\le1\), concentrating the masses as far as their common upper bound allows gives
\[
 \sum_wP(p_w)\ \le\ 2P(K)+P(1-2K)+o(1)=D+o(1),\qquad D<0.323 .
\]

## Enough signed triples inside a single interval of length N

The distributions of a uniform member of \(A\), divided by \(N\), converge to the law of \(U^3\) for \(U\) uniform on \([0,1]\). Write \(X,Y,Z\) for three independent variables with this limiting law, and \(Q=\mathbb P(X+Y\le1)\). By homogeneity \(\mathbb P(X+Y\le z)=Qz^{2/3}\) for \(0\le z\le1\). Hence \(\mathbb P(Z>X+Y)=Q/3\), while \(\mathbb P(X+Y-Z>1)\le1-Q\). The limiting fraction of signed triples with value in \([0,N]\) is at least \(2Q/3\); the endpoints have limiting probability zero.

After filtering, at least \((M^3/2)(2Q/3-D-o(1))\) signed triples remain in that interval, for only \(N+1\) possible integer values. The main coefficient exceeds one:
\[
 \frac{C^3}{2}(2Q/3-D)=
 \frac{3}{\Gamma(4/3)^3}(2Q/3-D)>1 .
\]
For conservative numerical checks, \(Q\ge8715/10000\) by counting grid cells whose upper-right corner \((i/100,j/100)\) satisfies \(i^3+j^3\le100^3\). One has \(\Gamma(4/3)<0.91\) by applying Jensen to \(t^{1/3}\) under density \(e^{-t}\) separately on the intervals with endpoints \(0,1/4,1,2,4,\infty\). Explicitly their upper bounds sum to \(\sum W^{2/3}J^{1/3}<0.907\), where \(W=e^{-a}-e^{-b}\) and \(J=(a+1)e^{-a}-(b+1)e^{-b}\). These loose bounds already give \(3(2(0.8715)/3-0.323)/0.91^3>1.02\).

It follows that there are at least a constant times \(N\) pairs of colliding signed triples. Each ordinary disjoint pair of ternary payments on the same total can induce only a bounded number of signed pairs, by choosing one of three labels on each side and an orientation. Ordinary totals are at most \(3N\), proving the assertion. Since \(A_2(3N)=O(M^2)\), some amount has \(\gg N^{1/6}\) ternary payments. This second moment can concentrate at sparse rank-one or rank-two totals. Controlling that concentration remains a separate requirement for a contradiction.
