# The first velocity outside the multiples of the minimum

Let $u$ be the least positive velocity on either side of a putative ordinary/exceptional collision ray. Let $b$ be the least positive velocity that is not divisible by $u$, when such a velocity exists. For an integer $N$ write
$$
L_N=\{iu:1\le i\le N\}\ \cup\ \{b+iu:0\le i\le N\}.
$$
The number of physical velocity classes along the whole ray is unrestricted. The following actual velocity counts hold in the two indicated progressions.

| Hypothesis | Conclusion |
|---|---|
| $b>3u$ | At least four distinct velocities lie in $L_3$. |
| $b>4u$ | At least five distinct velocities lie in $L_4$. |
| $b>12u$ | At least six distinct velocities lie in $L_{12}$. |
| $b>48u$ | At least seven distinct velocities lie in $L_{48}$. |

If $b>Nu$, any term at physical degree $iu$, $i\le N$, uses only velocities divisible by $u$. At degree $b+iu$ it uses exactly one other mark, because the whole degree is not divisible by $u$ and two nonmultiples would contribute at least $2b>b+Nu$. The nonmultiple is therefore $b+qu$ with $0\le q\le i$. This proves that the coefficient rows indexed by $(i,0),(i,1)$ are precisely the two-variable rows of the [transverse rectangle verifier](TransverseRectangles.md). Other velocities and offsets are unrestricted, including other residue classes immediately above $b$.

The three initial velocities $u,b,b+u$ must occur. Both $u,b$ are atoms. Without a separate velocity $b+u$, the only decomposition of that sum uses one $b$ and one $u$. The singleton comparisons at $u$ and $b$ equate the least ordinary and exceptional offsets in each class. Their mixed contribution at $b+u$ has coefficient order one on the ordinary side and two on the exceptional side, as the fixed-base factors are odd. This is the [distinct-atom argument](PrimitiveVelocityBound.md).

Using only these three classes, rows through $N=3$ are inconsistent. The fourth class has coordinates $(2,0),(3,0),(2,1)$ or $(3,1)$ if there are at most four available in $L_4$. For each of the four options, rows through $N\le4$ are inconsistent. This proves the first two claims.

For the third claim, suppose at most five classes occur in $L_{12}$. Apply the preceding argument to obtain the fourth point, then add the fifth point within the certified cutoff for that fourth choice. After removing duplicate pairs there are 12 possibilities. Seven fail a rectangular test through $N\le10$. For the other five, the axis alone has at most two distinct velocities and contradicts the already proved discrepancy by four times its maximum. In those five cases the respective axis cutoff is $8,8,12,4,4$. The [exact replay](verify-first-nonmultiple.cjs) regenerates all 12 pairs, including the allowed position of the last point, and checks each declared contradiction.

Finally six points are present in $L_{12}$ under $b>48u$. If these were the only points in $L_{48}$, at least two would be transverse ($b$ and $b+u$). There would be at most four axis classes, all of index at most 12. Their [four-class obstruction](FiveSmallSpeeds.md), including its one-, two- and three-class predecessors, yields a discrepancy in an axis degree at most $48u$. Every such row is unaffected by nonmultiples or higher axis speeds, which proves the final count.

These statements restrict hypothetical rays for the adjacent-support reduction [signed as receipt 52181](https://www.lefttosolve.com/r/52181). They hold for all mark multiplicities and all fixed bases. The signed registration retains the original problem credit to @kamijyojapan.
