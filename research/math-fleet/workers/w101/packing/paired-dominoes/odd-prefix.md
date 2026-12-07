# One separated pair in an odd oblong prefix

Let $N=2m+1$. Suppose all pairs $(2i-1,2i)$ except possibly the pair at $j$ are joined along their common side. The final oblong has dimensions $(2m+1)\times(2m+2)$. Every square has even side because every tile has even area.

In each board, alternate the signs of its columns and, separately, of its rows. Complete paired rectangles have even extent along both axes. Each exceptional oblong contributes to precisely one of the two balances in its own board. After division by two, a member of the separated pair contributes $+j$ or $-j$ and the last oblong contributes $+(m+1)$ or $-(m+1)$.

If all pairs are joined, the last oblong is the only nonzero contribution and cannot balance. If one pair is separated, the three nonzero contributions must occur in the same board and the same orientation class. Any distribution among two or more classes leaves a singleton in one class. Their signed total can vanish only if $m+1=2j$. Thus $N=4j-1$, and the only possible separated pair is $(2j-1,2j)$. For example, at $N=51$ it must be the pair $(25,26)$.

Transpose the common board to make the exceptional widths odd. The last oblong has height $4j$ and each of the shorter two has height $2j$. In every unit row there are zero or two active exceptional widths. Hence the long vertical interval is the symmetric difference of the shorter two. Its length equals the sum of their lengths, so the shorter intervals are disjoint and cover it. Their lower endpoints are the long interval's start and its midpoint. The two small odd widths start in columns of the same parity, opposite to the long one's column parity, by the signed balance.

For more separated pairs with indices $B$, summing the row and column balances over the boards gives the general necessary condition $(m+1)/2=|\sum_{j\in B} c_jj|$ with $c_j\in\{-1,0,1\}$. Each pair supplies two signs of absolute weight $j$. This condition concerns odd prefixes only.

The Lean file proves the signed-weight and common-class implications. The row interval argument above supplies the geometric consequence.
