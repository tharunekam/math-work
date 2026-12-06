# Counting plane pencils through points on a disjoint pair

Fix disjoint physical planes $P,R$. Let $E$ count coplanar pairs consisting of one line of $P$ and one line of $R$. Then

$$36\le E\le65.$$

Between six and 122 physical planes are disjoint from both. One ordered pair supports at most 352 reflected noncollinear triangles. The lower bounds for [the number of supporting pairs](joint-profiles.md) now use $E\le65$ directly.

## The 26 planes through an exterior point that miss a fixed plane

Fix $r\notin P$. Among the 143 planes through $r$, exactly 26 meet $P$ in a line, one on $r$ and each line of $P$. For $a\in P$, thirteen planes contain $ra$, of which six meet $P$ in one of its lines through $a$. The other seven meet $P$ only in $a$. Thus $13\cdot7=91$ planes through $r$ meet $P$ at one point, and the remaining 26 miss $P$.

For a line $M\subset R$, let $m(M)$ be the number of $P$-lines coplanar with $M$. Of the thirteen planes on $M$, exactly $2m(M)$ miss $P$, since their nonempty sections on $P$ partition its thirteen points into $m(M)$ triples and $13-3m(M)$ singletons.

Take $r\in R$. For each of the six lines $M$ of $R$ through $r$, discard $R$ from the $2m(M)$ planes disjoint from $P$ on $M$. The other planes obtained from different $M$ are distinct, since only $R$ contains two different lines of $R$ through $r$. The sum of the six odd numbers $2m(M)-1$ is at most 25, the number of planes disjoint from $P$ through $r$ apart from $R$. It is even, so it is at most 24. Consequently $\sum_{M\ni r}m(M)\le15$. Sum over the thirteen points of $R$. Each of its lines has three points, giving $3E\le195$.

## Common disjoint planes

Among the 240 planes disjoint from $P$, count those different from $R$ meeting $R$ in a line as $x_3$ and in a point as $x_1$. Each of the 26 lines $M$ of $R$ contributes $2m(M)-1$ such line intersections, so $x_3=2E-26$. Incidence with the thirteen points of $R$ gives $338=13+3x_3+x_1$. Hence $x_1=403-6E$. The remaining number of planes disjoint from both is

$$c=240-1-x_1-x_3=4E-138.$$

The number of these common planes through each point $z$ is even. To check this, sum $(1+|Q\cap P|)(1+|Q\cap R|)$ modulo two over all planes $Q$ on $z$. All nonzero plane intersections have odd size. Every list of at most three physical points lies in an odd number of planes, namely 143, 13 or one according to its span. The four terms in the expansion therefore all have odd total, since $P,R$ each have thirteen points. This proves the claimed evenness. In particular $c=2$ is impossible, since two distinct planes cannot cover each point of their union an even number of times. As $c$ is nonnegative and $2\pmod4$, it is at least six. This proves $E\ge36$.

## An upper bound on the triangles on one pair

Put $s_z=|t_z(P)\cap R|$. Their sum is 169, and the sum of $\binom{s_z}{2}$ is at most $3E\le195$ by the three local line profiles. Each matched set has at least the larger of the two lower bounds on its complete lines: the minimum in the [two local models](receipt.json) and $\lceil(12s_z-78)/4\rceil$ from the [empty direction blocks](nine-directions.md). Thus a center of weight $s$ can contribute at most $f(s)=\binom{s}{3}-\max(l_{\min}(s),\lceil(12s-78)/4\rceil)$ noncollinear triples. Possible largest weights are $2,3,4,5,6,7,8,9,13$ by the direction intersection gap. A largest weight $t$ bounds other weights by $\min(t,17-t)$ by the [two-center inequality](several-centers.md).

The [integer recurrence](physical-pencils.cjs) computes a maximum on these relaxed constraints. Each step chooses a positive weight $k$, reduces mass by $k$, deducts $\binom{k}{2}$ from the remaining collision budget and adds $f(k)$. In increasing order of the possible largest weight, the upper bounds are $0,56,129,191,260,301,343,352,337$. This gives 352 for every ordered pair. Run `node physical-pencils.cjs` for [the exact numbers](physical-pencils.json).
