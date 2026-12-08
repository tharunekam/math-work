# Characteristic two with fifth-root phase residues through eighteen sites

Let 5≤n≤18. If every phase of an actual equal-length edge ratio is a valuation unit with residue in μ₅ in characteristic two (equivalently, such a phase-ring specialization exists), there are at least two realized distances of multiplicity at most n. This proof permits arbitrary ramification and residue-field extensions. The finite palette theorem from ../small-residue-palettes/README.md is a classification-assisted conventional input. The result here uses only one valuation and one new 16-digit calculation.

## Clebsch graph bound

There is no physical equilateral triangle: its primitive cube root would retain order three, which is impossible in μ₅. The earlier deepest-grade result in ../small-residue-palettes/README.md gives the diameter D alone at the deepest grade under the one-rare hypothesis. At the next grade each child therefore has one site or two sites joined by a diameter. Fix a nonold edge and cut into affine translates of its scaled F₁₆, as in that earlier reduction. This partitions all n sites. In each resulting tile C the occupied digits are distinct elements of F₁₆; the double digits T⊆C are precisely its diameter pairs. Every cross pair is in one of three orbits H, αH, α²H with H=μ₅. All occurrences of a physical color from these orbits are preserved in the partition. Each of the k cross colors is globally abundant. Necessarily k≥7: if k≤6, some tile would have more than k times its site count in k lengths, violating the earlier equilateral-free palette theorem on k+1 lengths (including a possible internal D).

For one orbit, its adjacency graph on F₁₆ has degree 5, and all its nonconstant additive characters have eigenvalue at most 1. Indeed the elements of μ₅ sum to zero and span F₂⁴: a primitive fifth root has degree four over F₂ because 2 has order four modulo five. Hence each nontrivial {±1}-valued additive character takes value −1 on a positive even number of the five elements, giving eigenvalue 1 or −3. Scalar multiplication gives the same bound on the other two orbits. These are the Clebsch graphs in the 3-coloring of the complete graph on 16 vertices; only the explicit character calculation is used.

If a tile has s sites, t double digits, and multiplicities w_i∈{0,1,2}, a single orbit has weighted edge total E=(1/2)wᵀAw. Split off the constant vector (s/16)1. Since ∑w_i²=s+2t, the character bound gives

    E ≤ s²/8 + s/2 + t ≤ s²/8 + s.

A bank of three abundant hues has at least 3(n+1) edges globally. For n≤17 the sum over all tiles is at most n²/8+n < 3(n+1), so each bank has at most two hues, impossible for k≥7. For n=18 with two or more nonempty tiles, ∑s²≤17²+1, again too small for three hues. Thus all 18 sites are in one tile. At least one bank contains ≥57 edges. The sharper bound 57≤18²/8+9+t forces t≥8, hence t=8 or 9. All three banks are nonempty (each capacity is ≤3 by the same estimate).

## Two-radius observers of a diameter

Normalize any diameter pins to (−1/2,0),(1/2,0). For a one-hue neighbor bank at most two sites see both pins at that same length, by the intersection of two circles. For a two-hue bank at most eight sites see the pins: there are four assignments of the two radii to the ordered pins, each with at most two intersections. Moreover these sites cannot contain three further disjoint diameter pairs.

Every diameter endpoint is an extreme point, by strict convexity of the disk about its partner. Two disjoint diameters must cross in their relative interiors: if they did not, they would be two opposite sides of their convex quadrilateral, while the sum of its diagonals strictly exceeds the sum of those two sides. Each of three further diameter pairs would thus contribute one upper and one lower endpoint relative to the original pins.

Write r and s for the two allowed SQUARED radii. Off the perpendicular bisector there are at most two candidates on each side of the pin line, at horizontal coordinates ±a, with common absolute vertical coordinate b. On the perpendicular bisector at most one point on each side is extreme: any nearer point lies inside the triangle of the two pins and the farther point. Three further pairs therefore occupy all four corners (±a,±b) of a nondegenerate rectangle and two further points on the vertical axis, one on each side. At least one matched diameter joins two corners. The longest rectangle distances are its diagonals, and there is a global bound of 1, so the diagonals have length 1. The corners have norm 1/2. If each axis point were matched to a corner, the triangle inequality would force each axis point to have norm strictly greater than 1/2: equality would make the corner its antipode, which is off the axis. The two axis points would then be farther than 1 from each other. Consequently the axis points are matched and their heights sum to 1.

The two squared distances from a corner to the pins sum to 1, by a²+b²=1/4, so r+s=1. A bisector site's squared height is its squared radius minus 1/4. If both axis endpoints use the same radius their heights are both 1/2, forcing r=s=1/2. If they use different radii their squared heights sum to 1/2 and their heights sum to 1, again forcing both to be 1/2. Either way r=s contradicts the existence of an off-axis corner. This proves the bound of two further diameter pairs.

## Exact last occupancy count

In F₁₆ use polynomial X⁴+X+1 and code coordinates in its power basis. The three orbit difference sets are {1,8,12,10,15}, {2,3,11,7,13} and {4,6,5,14,9}. The executable tests all 371,800 labeled pairs T⊆C with |C|+|T|=18 and |T|∈{8,9}. For orbit h, let e_h(M) count unordered unweighted edges on M. Its total physical pair count in this orbit is exactly

    E_h = 2e_h(C)+2e_h(T)−e_h(C∖T).

Thus a bank has at most floor(E_h/19) abundant colors. Only 2,640 patterns have capacity for at least seven colors. At each doubled digit, if its neighbor digits contain more than two doubled digits or more than eight total sites, this bank must have at least three colors by the observer lemma. With more than one double or more than two total sites it needs at least two. No pattern satisfies all its lower and upper bounds. This rules out n=18. At 19 sites this exact argument does leave candidates; it does not prove the unrestricted μ₅ case.

Run `node eighteen-clebsch.mjs` for the complete final check. The graph estimate and geometric lemma are conventional proofs. ../EighteenClebsch.lean checks their numerical endpoint identities separately; it does not claim a native proof of the full valuation implication.