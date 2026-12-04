# A collision pattern with an exact smaller matching law

The two rounds in **square-collision-groups.md** leave fresh independent unit exponentials at the positive cells conditional on all minimizing labels. Some of its unsuccessful zero graphs therefore admit an exact further reduction even though a general minimum-cover step is dependent.

For a deterministic $k$-by-$k$ cost matrix, let $A,B$ be selected row and column sets with $a=|A|$, $b=|B|$ and $h=k-a-b\ge0$. Assume all entries in $A\times B^c$ and $A^c\times B$ are zero and all costs are nonnegative. The minimum perfect-matching cost equals the minimum $h$-matching cost in $A^c\times B^c$. Indeed any permutation using $j$ entries in $A\times B$ uses $h+j$ in the uncovered block, whose cost is at least that of an $h$-matching. Conversely, after any $h$-matching inside the block one has $b$ unmatched rows of $A^c$ and $a$ unmatched columns of $B^c$. Match them bijectively to $B$ and $A$ on the two zero rectangles. This proves equality regardless of the entries in $A\times B$.

In the square exponential model with $k\ge3$, consider the first-round event that all $k$ columns choose the same minimizing row, followed by the event that all $k-1$ newly exposed empty rows choose the same minimizing column. Their joint probability is $k^{1-k}k^{2-k}=k^{3-2k}$. Their union over the choices of row and column already enters these factors. The resulting residual matrix has zeros on a full row and a full column, and fresh independent unit exponentials elsewhere. Applying the deterministic identity with $a=b=1$ gives the **conditional matching-cost law**
$$
 C\ \stackrel{\mathrm{law}}=\ G+C_{k-2,k-1,k-1},
 \qquad G\sim\operatorname{Gamma}(2k-1,\mathrm{rate}\ k),\quad G\perp C_{k-2,k-1,k-1}.
$$
The $k$ column minima and $k-1$ second-round row minima account for $G$. Conditional on the labels the remaining entries are independent of those minima. The law is the same for all permitted labels, hence also conditional on the union of these events. Thus this part of the full MGF is exactly $k^{3-2k}w^{2k-1}F_{k-2,k-1,k-1}(z)$, with $w=(1-z/k)^{-1}$. It explicitly relates one class of balanced patterns to a smaller near-perfect matching problem. The other patterns still enter the unconditional MGF, so the recursive identity gives no full-disk conclusion by itself.
