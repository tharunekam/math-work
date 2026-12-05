# Necessary corner conditions for oblong tilings

Let the board side be `S`. An oblong of positive label `k` has dimensions `k` by `k+1` in either order. Each label is used once in the entire packing.

## Incident boundary neighbors

Rotate the lower-left corner tile to the coordinate frame with origin `(0,0)`. Write its width and height as `w,h`. The next bottom-edge tile starts at `(w,0)`, and the next left-edge tile starts at `(0,h)`. Full coverage of the first cell past each endpoint gives these neighbors whenever the corner tile does not span the side. If the first neighbor is taller than `h` and the second is wider than `w`, the two cover the same integer cell `(w,h)`. Consequently a corner tile of label `a` has a boundary neighbor of label at most `a+1`.

Suppose every corner of a board has label at most `K` and `S > 3K+4`. Select one such neighbor at each corner. Two opposite edges cannot share a selected tile. A tile on two perpendicular edges contains their common corner. Along the same edge, the two corner tiles and a shared neighbor have total length at most `(K+1)+(K+2)+(K+1)=3K+4`. These observations also prevent a corner tile serving as the selected neighbor at another corner. Thus there are eight distinct labels through `K+1`, giving `K ≥ 7`. On two sufficiently wide boards there are sixteen such labels, giving `K ≥ 15` for their common maximum. The Lean source `Corner.lean` states the local coordinate implication over the existing certificate's separation predicate, the edge-length inequality, and the cardinal bound under explicit injectivity.

## Finite patch condition

Take the `L×L` integer cells based at a physical corner. For any tile of label at least `L` meeting this patch, its lower-left coordinates are less than `L` and both extents are at least `L`. Its intersection contains the cell `(L-1,L-1)` and is an upper-right rectangular quadrant of the patch. Separation allows at most one such tile. A tile of label less than `L` has both dimensions at most `L`. If `S ≥ 3L`, it cannot meet two corner patches of the same board. Tiles on distinct boards are already distinct.

For each proposed small corner label the enumerators fill the patch with distinct smaller tiles, clipping at its top and right boundaries, and allow one optional upper-right quadrant for all large tiles. Transposing the patch permits the first small tile's longer side to be horizontal. At the first free cell in row-major order any covering tile must start at that cell, since starting lower or farther left overlaps an earlier filled cell. The skyline implementation uses the same necessity with column heights. Both retain the inclusion-minimal completed label sets for each corner label. If a genuine packing existed, its disjoint patch inventories would contain disjoint minimal sets.

A patch covered by exactly one small tile requires label `L-1`. Otherwise that small corner tile reaches neither side, and the one large quadrant would need both `(0,L-1)` and `(L-1,0)` while avoiding the origin. Consequently at most one selected patch can have a singleton inventory. In a matching of `p` corner patches among `L-1` small labels, each retained inventory has size at most `(L-1) - (2(p-1)-1)`. The eight-corner search uses this bound.

At `L=11`, every square of side at least 33 has some corner label at least 10. Two independent geometrical enumerators and two independent disjoint-set searches agree. The positive matching at corner maximum 10 is only a matching of local inventories. The explicit receipts in this directory specify the board-size hypotheses and the finite scope. Run `python3 validate_corner_patch.py 11 4` to reproduce the four-corner result.
