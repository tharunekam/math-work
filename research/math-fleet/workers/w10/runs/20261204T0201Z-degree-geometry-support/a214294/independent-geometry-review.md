# Independent review of the three-hole obstruction

**The theorem holds for ordinary V-pentominoes, and the upper bound of two fillable holes is attained.** A V has a unique elbow, two further cells along one horizontal ray, and two along one vertical ray. The four choices of the two signs include every rotation and reflection, since exchanging the equal-length arms introduces no further orientation.

Place the old board above \(y=0\). A new tile covering \((h,0)\) must avoid \((h-1,0),(h+1,0),(h,1)\) whenever those cells retain their old tiles. If the covered cell lies on the horizontal arm or is the elbow, the V occupies a forbidden horizontal neighbor. If it is the midpoint of the vertical arm, one of its two neighbors is \((h,1)\). Thus the covered cell is a vertical tip, its elbow is at \((h,-2)\), and its horizontal arm extends left or right along \(y=-2\). At holes \(h,h+2,h+4\), the middle tile’s horizontal endpoint is the elbow of the left or right tile. The three covering tiles must be distinct because their forced elbows occur at different abscissae. This justifies applying pairwise disjointness to the two adjacent pairs. The proof needs no assumption about how the exterior is tiled.

**A realizable old packing.** In the rectangle \([-3,7]\times[0,3]\), take the following seven tiles. Each tuple gives the elbow coordinates and the horizontal and vertical signs, in that order.

| Tile | Elbow | Signs |
|---|---|---|
| A | \((1,2)\) | \((-1,-1)\) |
| B | \((3,2)\) | \((+1,-1)\) |
| C | \((-3,0)\) | \((+1,+1)\) |
| D | \((7,0)\) | \((-1,+1)\) |
| E | \((-2,1)\) | \((+1,+1)\) |
| F | \((6,1)\) | \((-1,+1)\) |
| G | \((2,3)\) | \((+1,-1)\) |

They occupy 35 distinct cells. Their edge row contains every cell from \(x=-3\) through \(7\) except \(0,2,4\), and both rows at heights 1 and 2 are full. Thus the three holes really are empty and all their required old neighbors are occupied. For any chosen pair \(a<b\) of the three, add new tiles with elbows \((a,-2),(b,-2)\), vertical signs \(+1\), and horizontal signs \(-1,+1\) respectively. They touch the old half-plane only at the chosen holes. Their horizontal arms point away from one another, so the two new tiles are disjoint. Either tile alone also fills a single hole. This construction attains two while keeping every old tile.

The Lean corollary allows an arbitrary set of old occupied cells. Its preservation assumption automatically forces a newly covered hole to lie outside that set. The example realizes the assumptions with an actual finite packing. The theorem bounds coverage of the three specified holes under retention. Other holes may remain, old tiles may be moved in another construction, and maximum square packing numbers require further arguments.

The source SHA-256 is \(\texttt{901d511d5583192d8faa890c37994f34040147b1c047292bd50834b06f827c5a}\). I verified the source hash, inspected the existing Lean receipt, and independently enumerated the 20 possible placements through the origin, the eight horizontal-direction triples, and the explicit packing coordinates. The existing receipt records Lean 4.36.0, no warnings or errors, and the standard three axioms. [Machine-readable review and witness](independent-geometry-review.json) · [Checked Lean source](RetainedExtensionObstruction.lean) · [Existing compiler receipt](RetainedExtensionObstruction-check.json)
