# Additive colorings of the six 134-square complements

Each of the six physical 58-square inventories in W101 commit `0213263c2a99cc4657c6aa041863213424248dd4` leaves 25 distinct oblongs with total area 134². All six complements contain labels 33, 34, 35 and 36. These four already determine all translation-invariant additive cell colorings over an arbitrary abelian group.

## The finite-board theorem

Put a group element F(x,y) on each unit cell of the 134-square. Suppose every permitted fixed orientation of each of those four tiles has the same total at all its valid integer origins. Both orientations are permitted, and for now their totals can differ. There are elements a,b,u with 2u=0 such that F(x,y) is a on cells of even x+y and b on odd cells, plus u on odd y. Conversely all such colorings satisfy the placement conditions for every oblong. If tile totals must also agree upon rotation, then u=0.

For a fixed y define H_h(x,y) as the sum of the h cells above and including (x,y). Subtracting two adjacent width-w, height-h placements shows H_h(x+w,y)=H_h(x,y) wherever both column strips fit. For h=34 the available widths are 33 and 35. For h=35 they are 34 and 36. For h=36 they are 35 and 37. On the integer interval from 0 to 133 the graph using either of the two corresponding step lengths has respectively one connected component, the two parity components, and one connected component. The adjacent verifier checks every vertex and edge rule by breadth-first enumeration.

The 35-strip is therefore two-periodic horizontally and the 34-strip is constant. Their differences H_35(x,y)-H_34(x,y) and H_35(x,y)-H_34(x,y+1) recover the individual cells at y+34 and y. For origins 0≤y≤99 these cover every row. Thus F is two-periodic horizontally. Exchanging axes proves the same vertically.

Write the parity array by rows as (a,b) and (c,d). Horizontal constancy of the 34- and 36-strips gives 17(a+c-b-d)=18(a+c-b-d)=0. Their difference gives a+c=b+d. Exchanging axes gives a+b=c+d. Hence a-d=b-c=c-b and is killed by 2. Set u=a-d. Then c=b+u and d=a+u as claimed. A checkerboard contributes half of a tile's area of each color. Translating the stripe part through one row has no effect when the height is even. For odd heights its width is even and so kills u. This proves the converse.

The orientations 33×34 and 34×33 at the origin use 33·17 and 34·16 odd-row cells. Their difference is 17, so equal totals upon rotation require u=0. All rotation-independent additive colorings consequently reduce to the checkerboard; each tile and the square has equal areas of both colors. With fixed orientations the extra stripe requires an even number of tiles whose vertical side is 2 modulo 4. The 134-square has an even total odd-row area. The horizontal version follows by swapping axes.

## Complete-section witnesses

In every tiling a label k appears with span k in k+1 sections and with span k+1 in k sections, after all horizontal and vertical unit sections are combined. Every section is a distinct-label sum of 134. The certificate contains 268 *integer* such sections per inventory, attaining the exact demand for each of its 50 span choices. Consequently a linear bound obtained by adding a common inequality over all complete independent sections and using only the combined span counts cannot exclude any of the six.

The certificate also gives a single assignment of global rotations for each inventory that obeys both stripe conditions. For that assignment it supplies positive rational combinations of complete horizontal sections and complete vertical sections whose total incidence of each label equals its required perpendicular side. We verified all numerators and denominators by integer arithmetic. These witnesses satisfy the full fractional single-axis configuration equations simultaneously. Each section occupies an abstract single line. The witnesses do not determine contacts, coordinate order or whether successive sections of a tile are contiguous.

Run `node verify-profiles.mjs` from this directory. For the integer combined witness the dimension code 2i means span k and 2i+1 means span k+1 for the ith complement label k in increasing order.
