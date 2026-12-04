# Which isolated edge holes can a V-pentomino extension fill?

Consider an axis-aligned old square inside a larger board. Keep all old tiles fixed. On one straight side of the old square, let $h_1<\cdots<h_r$ be the tangential coordinates of uncovered **noncorner** cells with no uncovered edge-neighbor inside the old square. Assume that at least two exterior cell layers are available along the side. The question here is whether new V-pentominoes can fill specified holes simultaneously. Other parts of the larger board may remain uncovered.

## The two choices

An isolated noncorner hole has only one neighbor that a new tile may use, directly outward. In the V's edge-adjacency graph, all cells except its two terminal tips have two neighbors. Thus the hole must be a tip. The elbow is two cells directly outward. The other arm occupies a tangential interval of three cells at that second exterior layer. It has precisely two possible intervals:
$$
 L_h=[h-2,h],\qquad R_h=[h,h+2].
$$
All endpoints here are integer cell coordinates. Both intervals have $h$ as an endpoint because the elbow is an endpoint of the tangential arm. The centered interval $[h-1,h+1]$ cannot occur. On the first exterior layer, either choice for $h$ uses only coordinate $h$. Hence tiles belonging to different holes conflict exactly when their intervals on the second layer intersect.

A choice extending beyond the larger board is unavailable. If exterior cells have already been reserved, delete each choice meeting a reserved cell at either layer. The remaining argument applies with those individual choice restrictions. The treatment of the two endpoints of a side is given below.

## Exact spacing criterion

First suppose both choices are available at every hole. Split the sorted holes into consecutive blocks at each gap **at least five**. Then all holes are simultaneously fillable **if and only if each block contains at most one gap of two or less**. Same-side isolated holes are never one apart, so here a short gap means a gap of two.

For consecutive holes at distance $g$, disjoint intervals must occur in the same order as their holes. The allowed orientation pairs are

| Distance $g$ | Allowed adjacent pairs |
|---|---|
| 1 or 2 | $LR$ |
| 3 or 4 | $LL,LR,RR$ |
| At least 5 | All four |

For example, $R_h$ followed by $L_{h+g}$ requires $h+2<h+g-2$, i.e. $g\ge5$. The other three comparisons similarly give the table. Pairwise compatibility of consecutive intervals suffices because their order is fixed.

Within a block, the orientations must be some number of $L$'s followed by $R$'s. Every short gap forces the unique switch from $L$ to $R$. Two such gaps in one block are impossible. If there is exactly one, switch there. If there is none, choose all $L$. The assignments on different blocks are independent. Thus three isolated holes at $a,a+2,a+4$ already forbid filling all three, although their nine tangential cells fit the coarse span count exactly.

**With restricted choices**, the same criterion has an exact boundary version. For a block of $b$ holes choose $t\in\{0,\ldots,b\}$ and set positions $1,\ldots,t$ to $L$ and the rest to $R$. For every short gap between positions $i,i+1$, require $t=i$. If a position $i$ allows only $L$, require $t\ge i$; if it allows only $R$, require $t<i$. A position admitting neither orientation makes the block impossible. The necessary and sufficient condition is that these restrictions on $t$ have a common solution in each block.

A constructive greedy test gives the same answer. Visit the holes from left to right, taking the leftward interval whenever it is available and starts after the previous interval ends. Otherwise take the rightward interval if it satisfies both conditions. Failure of both choices proves infeasibility: after each processed hole the greedy right endpoint is the smallest attainable for the prefix, so no other prefix can make room the algorithm missed.

## Including the endpoints of the old side

For an isolated hole at an old corner (with old side length at least two), there are exactly five candidate V placements before checking availability on the larger board. The corner can be the elbow, with both arms pointing outward along the two exterior neighbor directions. Alternatively, it can be a tip, with one of those two outward normal directions for its first arm and either perpendicular direction for the arm at the elbow, giving four choices. An intermediate cell of a straight arm has two opposite neighbors, which would include an interior edge-neighbor of the corner. That case is impossible.

Thus the all-holes test extends to **every** isolated set on a single closed side. For each included endpoint retain its feasible candidates. Test the at most $5^2$ endpoint-placement pairs, discarding any pair whose tiles overlap. With their cells reserved, remove the intersecting choices at the noncorner holes and apply the block test above. Every simultaneous extension restricts to one of these pairs, and a successful block test constructs an extension. To maximize the number filled, allow the additional option of skipping each endpoint and combine the at most $6^2$ endpoint choices with the interval-scheduling result below. This does not assume either endpoint can actually be reached inside the larger board.

There is also a whole-perimeter corollary. Tiles covering noncorner isolated holes on different old edges never intersect. For instance, at the top edge their outermost row is two layers above the old square and extends at most one column beyond its left or right end; their first exterior row stays strictly between the side ends. At the left edge, the outermost column is two layers to the left and extends at most one row above the top, while its first exterior column stays strictly between the top and bottom ends. These descriptions are disjoint. The other adjacent pairs follow by symmetry, and opposite edges are disjoint immediately. Fix all corner tiles first (at most $5^4$ choices for specified corners). Each of the four straight-side problems can then be decided independently after reserving the corner tiles. With a skip choice at each corner, the maximum number of simultaneously fillable isolated perimeter holes can likewise be computed by four interval schedules for each of at most $6^4$ corner choices.

## How many holes can be filled?

For any prescribed hole set, collect all available intervals, including both choices whenever they fit. A largest family of pairwise disjoint intervals gives the maximum number of simultaneously fillable holes. It can be obtained by repeatedly taking the available interval with earliest right endpoint and discarding the intervals it meets or that lie earlier. The usual exchange argument proves optimality: replace the earliest-ending interval in a maximum family by the globally earliest-ending candidate, which leaves every later interval available. Both orientations for one hole meet at that hole's coordinate, so the algorithm can count each hole only once.

For $r\ge1$ isolated holes at $a,a+2,\ldots,a+2(r-1)$, with both orientations available, the exact capacity is
$$
  1+\lfloor r/2\rfloor.
$$
For an empty set it is zero. Index the holes from 1. Select index 1 and every even index. The selected indices have at most one gap of one index unit, at the beginning, and subsequent index gaps are two. The criterion therefore constructs all $1+\lfloor r/2\rfloor$ tiles.

Conversely, let $i_1<\cdots<i_k$ be a fillable selection, $k\ge2$. Break it into $c$ blocks at index gaps at least three, which correspond to tangential gaps at least six. Each block has at most one index gap of one. Start with two index units for each of the $k-1$ gaps. At most $c$ short gaps reduce this sum by one each, while the $c-1$ interblock gaps increase it by at least one each. Hence
$$
r-1\ \ge\ i_k-i_1\ \ge\ 2(k-1)-c+(c-1)=2k-3.
$$
This gives $k\le1+\lfloor r/2\rfloor$ as required.

These claims are finite geometric statements about extensions that keep previously placed tiles. They can audit a proposed construction without a full-board packing search. They do not determine the unrestricted maximum on the 35-square or on arbitrary squares.
