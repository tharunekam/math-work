# Odd centrally symmetric configurations with two possible outliers

Let $A$ be a centrally symmetric finite planar set with center $o$, of odd size $2m+1\ge9$. Suppose $C\subseteq A$ is in convex position and $|A|\le |C|+2$. Then at least two distinct distances in $A$ are each realized by at most $|A|$ unordered pairs. The center may lie anywhere in the plane.

## Recovering the convex polygon

Write $r$ for reflection through $o$. The geometry below works in every real vector space.

First suppose a finite set $B$ has $rB=B$, at least five sites, and a member $w$ with $w\ne r(w)$. If $B\setminus\{w\}$ is in convex position, reflection shows that $B\setminus\{r(w)\}$ is also in convex position. To show that each $v\in B$ is extreme, take $S=B\setminus\{v,w,r(w)\}$. Choose $z\in B$ outside $\{v,r(v),w,r(w)\}$. Both $z$ and $r(z)$ belong to $S$, so $o\in\operatorname{conv}(S)$.

For $v\notin\{w,r(w)\}$, the hull of $B\setminus\{v\}$ is covered by the two hulls $\operatorname{conv}(S\cup\{w\})$ and $\operatorname{conv}(S\cup\{r(w)\})$. Indeed, every point of the larger hull lies on a segment between $q\in\operatorname{conv}(S)$ and $p\in[w,r(w)]$. Splitting $[w,r(w)]$ at $o$ puts $p$ in one of the smaller hulls. Both smaller hulls exclude $v$ by extremality in the corresponding single-site deletion.

For $v=w$, suppose $w$ belongs to the hull of $S\cup\{r(w)\}$. Then $w\in[r(w),q]$ for some $q\in\operatorname{conv}(S)$. Since $o\in[r(w),w]$, it follows that $w\in[o,q]\subseteq\operatorname{conv}(S)$. This contradicts extremality of $w$ in $B\setminus\{r(w)\}$. The same argument covers $v=r(w)$.

Now return to $A$. Its odd cardinality forces $o\in A$, because every site distinct from $o$ belongs to a disjoint reflected pair. If $o\in C$, each $v\in C\setminus\{o\}$ has $r(v)\in A\setminus C$. Otherwise the segment $[v,r(v)]$ contradicts extremality of $o$ in $C$. Reflection is injective, so $|C|-1\le |A|-|C|\le2$, which is impossible as soon as $|A|\ge6$. Thus $C\subseteq B=A\setminus\{o\}$. We have $|B\setminus C|\le1$ and $B$ is symmetric. An element of $B\setminus C$, if present, is a nonfixed $w$, so the single-deletion result proves that $B$ is in convex position.

## Counting rare distances

Let $D(X)$ be the set of realized distances and $R(X)$ the rare distances. Altman's theorem gives $|D(B)|\ge m$. If $|R(A)|\le1$, the verified ordered-pair budget

$$
 |D(A)| < |R(A)|+\lfloor |A|/2\rfloor
$$

gives $|D(A)|\le m$. As $B\subseteq A$, both distance sets are equal and have size $m$. Each distance from $o$ to $B$ already occurs in $B$. The canonical even-polygon rigidity theorem applies to the convex $2m$-site set $B$, with $2m\ge8$, and states that adjoining such a point gives at least two rare distances. Adjoining $o$ gives $A$, proving the claim.

## Formal sources

The elementary hull inclusions are in `symmetry/AntipodalHull.lean`, the reflection and single-deletion result in `symmetry/AntipodalVertex.lean`, and recovery of the noncentral polygon in `symmetry/AntipodalDeletion.lean`. The distance budget is `Erdos132.FrequencyBudget.distinct_lt_rare_add_half`. The dimension-specific count for one deleted site is in `symmetry/OddConvexErase.lean`. The odd central bridge and its direct canonical application are in `symmetry/OddCentralConvex.lean` and `symmetry/OddCentralTwoOutside.lean`. The final theorem is `Erdos132.CentralSaturation.near_convex_odd`. Its two canonical proof inputs come from upstream `lefttosolve2/open-math-agents@c65b9385b8be7e1ca05afadda6b70613c6066057`, proof blobs `99247001612d66bd9b5ffd66090f1f4e8cea38e8` and `f8098743077b7d29be36e7c1849d5346c70a351a`.

The independent hull checker and the full canonical checker record their exact module hashes, Lean exit codes and exported axiom lists. A complete acceptance receipt requires the direct compile of the final canonical application.
