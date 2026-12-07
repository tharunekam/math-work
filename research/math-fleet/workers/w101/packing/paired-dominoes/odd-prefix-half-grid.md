# Two necessary square tilings for an odd prefix with one separated pair

For a prefix of length $4j-1$ with precisely one separated consecutive pair, the three exceptional labels are $2j-1,2j,4j-1$. The argument in `odd-prefix.md` puts them on one board, with parallel odd dimensions. Transpose this board to make these widths. Treat every joined pair as a single even rectangle. Each vertical unit column is filled by even heights, hence every horizontal edge of any rectangle has even ordinate. All other boards consist entirely of even-by-even rectangles.

To obtain a normalized tiling, halve the ordinates and replace each abscissa $x$ by $\lfloor x/2\rfloor$. Another normalized tiling uses $\lceil x/2\rceil$. Both maps are nondecreasing and send the outer endpoints of an even square to the endpoints of its half-size square. On each row, adjacent intervals still share their common breakpoint. They cover the row in the same order, with no overlaps of positive length. A zero-width piece may be dropped. Each even width becomes exactly half its original value under either rounding.

The two smaller odd widths start at columns of equal parity, opposite to the largest one's parity. According to the parity of those two starts, the floor and ceiling choices realize the following two inventories in one order or the other. Every joined pair contributes the same $i\times2i$ domino for $1\le i<2j$, $i\ne j$. The three exceptional rectangles have dimensions

| Original label | First inventory | Second inventory |
| --- | --- | --- |
| $2j-1$ | $(j-1)\times j$ | $j\times j$ |
| $2j$ | $j\times j$ | $(j+1)\times j$ |
| $4j-1$ | $2j\times2j$ | $(2j-1)\times2j$ |

All three exceptions are on one board in both tilings, and the entire set of square side lengths is the same for both inventories. At $j=1$, omit the zero-width exception in the first inventory. The computations may allow independent rotations of the exceptional pieces, which enlarges the set of normalized tilings and keeps a negative result valid.

The fixture at $j=2$ starts from the whole unscaled prefix $1,\ldots,7$, tiled into a $12\times14$ rectangle. The reflected and original layouts both round to exact $6\times7$ rectangles in both ways. It tests the local transformation independently of the outer square restriction. The Lean source proves the monotonicity, even and odd extent identities, and adjoining-interval identity used by the transformation.
