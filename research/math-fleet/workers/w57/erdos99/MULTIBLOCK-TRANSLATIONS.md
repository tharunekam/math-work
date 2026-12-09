# Independent translations of all original unit components

Let P be a labeled finite planar placement with all distinct-site distances in [1,D]. Suppose it is triangle-free and maximizes the number of unit edges among all triangle-free placements within this diameter budget that preserve every unit-edge vector of P. Let P be partitioned into any blocks with no unit edge between different blocks. For **any** independent planar translations of the blocks that keep all distances at most D, the translated placement remains one-separated.

This applies to the relative-maximal representative that can be selected starting from any triangle-free global optimizer. It allows different translation vectors on different unit components. An arbitrary diameter-feasible endpoint can gain a unit triangle.

## Opening the upper constraints

Suppose a diameter-feasible tuple of translations produces a distance below one. Merge blocks receiving the same vector. Cross-block distances at the original position are strictly larger than one. Each cross upper constraint is a closed disk constraint on a relative translation. Its two displacement endpoints are distinct and belong to this disk. Every strict convex combination of those endpoints lies in the open disk. Choose a single time strictly between zero and one, close enough to one that a chosen overlap persists. At that time all cross upper bounds are strict. By continuity and finiteness, there is a product of open neighborhoods of the block translations on which these strict upper bounds and the chosen strict overlap persist.

## Separating block-pair speeds

Number the merged blocks by distinct nonnegative integers and write their current velocity vectors as v_i in the complex plane. Within the open product neighborhood one can choose new v_i so every speed |v_i-v_j| is positive and different unordered block pairs have different speeds. For a direct proof, perturb each velocity by delta times 2^i in a fixed real coordinate direction. For i<j, the squared speed is a real polynomial in delta with leading coefficient (2^j-2^i)^2. These coefficients are nonzero and pairwise different. Indeed, the exponent of 2 dividing 2^j-2^i is i since 2^(j-i)-1 is odd, and then the difference determines j. Thus the difference of the squared-speed polynomials for any two different unordered pairs is a nonzero quadratic. Exclude its finitely many real roots and the roots for zero speeds. Arbitrarily small perturbations remain available.

## Reducing all contact constraints to circles in one plane

Orient every cross pair of labels from the smaller block index i to the larger block index j. For the first label at p and second at q, put u=v_i-v_j and c=q-p. Under displacement s z v_i for every block i, this pair has unit distance precisely when
$$
  |s z-c/u|=1/|u|.
$$
Here s runs from zero to one and z is common to all blocks. Different unordered block pairs have distinct speeds, hence distinct radii. For one block pair the relative velocity u is fixed, so two constraints give the same circle exactly when their original differences c agree. Those pairs form a matching. A given label on either side determines its opposite label uniquely, since the original placement is injective.

Any two distinct circles in the complex plane meet in at most two points. For unequal centers, subtract their squared-distance equations to obtain a real line, and intersect that line with one circle. For common centers and unequal radii, the intersection is empty. The union of all intersections of nonidentical constraint circles is finite. The origin belongs to none of the circles because all original cross distances exceed one.

Take z=1+ia with real a sufficiently small to retain all strict endpoint inequalities. For a fixed nonzero forbidden point w, the equation w=s(1+ia) with 0<s<=1 forces s=Re(w) and then a=Im(w)/Re(w). Avoid the resulting finite set of slopes. Along the path from zero to z the upper constraints hold by convexity.

The initially separated placement has a cross overlap at the endpoint. The first time a cross distance reaches one exists and is positive by continuity and finiteness. At that time all contacts being added correspond to the same constraint circle. They therefore form a matching between just two blocks. All within-block configurations are unchanged and no original cross unit edges existed. A newly created triangle would require at least two new cross edges sharing a label, contradicting the matching. The first-contact placement is feasible and triangle-free, preserves all original unit-edge vectors, and has more unit edges. This contradiction proves the claim.

## Consequence for the space of translations

The full intersection of the cross-diameter constraints, viewed in the product of block-translation spaces modulo common translation, automatically enforces every lower unit separation constraint. For a partition of an actual global optimizer, every placement in that intersection remains globally optimal and retains each old unit edge. Triangle-freeness is guaranteed at the specially selected first-contact perturbation used in the contradiction. The original eventual assertion about all optimizers remains open.
