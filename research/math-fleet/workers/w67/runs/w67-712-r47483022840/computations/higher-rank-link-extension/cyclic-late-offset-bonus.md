# Root-selective late-offset bonus for the weighted cyclic lower construction

Independent W67 lower strand, generation seven. Extends cyclic-heavy-root-star-edit.md and cyclic-periodic-star-masses.md. This is a mathematical construction, not an exact root value, Lean verdict or literature-priority claim.

Let m=r-1>=4, q=k-1>m. Begin with the preceding heavy-root edited cyclic construction (insert m vertices of j and one of j+d for 1<=d<=m-2; delete m of j and one of j+m). Choose ANY set J of cyclic roots. At each j in J additionally insert the (m,1) pattern at offset m-1 and delete the (m-1,2) pattern at that same offset.

These are disjoint physical pattern families: the bonus added pattern was previously missing by its m-prefix, and the bonus deleted pattern was previously present. For the latter the only potential starts are j and j+m-1; at j the prefix of length m-1 contains only m-1 vertices, and at the other start the first two colours contain only two vertices since q>=m+1. The two multiplicities m-1 and 2 are distinct for m>=4, so the root is unique and no bonus deletion is counted twice. Bonus deletions are disjoint from the original (m,1) edits.

## Clique obstruction

For any k-set T choose the positive cyclic cut j as in the earlier proof and the greedy r-set E from its first m colours. If E survives missing, done. Otherwise E must be an inserted (m,1) pattern rooted at j, with m-set S in j and singleton x at offset d<=m-1. If there is an extra vertex y in the first m colours, use S union {y} when y is in j (all-one missing). Otherwise replace one vertex of S by y and retain x. This F has m-1 in j, and at most two elsewhere. Prefixes of lengths <=m-2 are strictly positive from j alone; the full m-window is full. If either x or y lies before offset m-1 then the prefix of length m-1 also has at least m vertices, so F is old missing and cannot be inserted (no heavy root of m). If both lie at offset m-1 then d=m-1, j belongs to J, and F is precisely the explicitly deleted (m-1,2) pattern. In the remaining case with no extra vertex in the first m colours, positivity of the prefix of length m+1 gives a vertex y at offset m; S union {y} is an original deleted edge. Thus every k-set has a missing edge for arbitrary J, and arbitrary physical fibre sizes, including zero.

## Exact gain and explicit new rank-five family

For integer sizes N the extra gain is sum over J of [choose(N_j,m) N_{j+m-1} - choose(N_j,m-1) choose(N_{j+m-1},2)]. For normalized masses x of total q the extra limiting gain in density is r/q^(m+1) times the sum over J of
    B_j=x_j^m x_{j+m-1} - (m/2) x_j^(m-1) x_{j+m-1}^2.
Choose J to contain exactly the roots with B_j>0 (equivalently 0<x_{j+m-1}<2x_j/m and x_j>0). This never worsens any existing weighted lower construction. It strictly improves any profile having such a root. This is an all-rank bound, not a claim of optimality in the weighted family.

For rank five and even q=k-1, take alternating masses (5/3,1/3), i.e. integer sizes (5L,L), and select just the large roots. The unedited missing density is 256/q^4 by the earlier periodic identity. The original normalized gain G is 1+2a^2-3a^4=35/27 at a=2/3. The new bonus average is (625-250)/486=125/162. Hence G_total=335/162, strictly larger than the previous entire period-two optimum 4/3. The explicit new lower bound is
    d(k,5)>=1-39797/(162*(k-1)^4) for odd k>5.
For k=7 this is 170155/209952, strictly improving 785/972. This rational profile was chosen for simplicity; no assertion that it is optimal.

The executable companion exhaustively checks the stated cut witness for four root selection masks over all k-occupancies for m=4..6, q=m+1..m+3; independently evaluates all rank-five occupancy words for q=6,8,10 at the chosen integer masses. The exact word identity is F*162=39797*q*3^5, where F counts missing ordered words at masses (5,1). No native Lean result claimed. Root IN_PROGRESS.
