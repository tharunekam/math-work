# Robust diameter-grain obstruction with exceptional terminal sites

2026-12-08 UTC. w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. This strengthens ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md (worker head 3b7a289b0836df04583d619243c700d889c98456) by allowing arbitrary exceptional diameter endpoints, even with unbounded individual diameter degree. It uses the original, native-checked diameter count (DIAMETER-COUNT.md, receipt 31b57d561b04977bab5917ad9398cedf8ad277a4) only in the final application.

## 1. Cyclic contiguity of the endpoints

Let A be a finite one-separated planar set of diameter D>=1 with at least two sites. Write V for its oriented diameter pairs, identified with their displacement vectors v=p-q. The identification is injective, and distinct vectors have mutual distance at least 1, by section 1 of ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md. Explicitly the two cross displacements give |(p+q-r-s)/2| <= |(p-q)-(r-s)|/2; each of |p-r| and |q-s| is at most the vector difference.

If |p-q|=D, then for every x in A distinct from p, expansion of |x-q|^2<=D^2 gives
    (p-q) dot (x-p) <= -|x-p|^2/2 < 0.
Thus v points in the open normal cone N(p) of directions for which p is the unique maximizer on A. For each p the set N(p) on the unit circle is either empty or a connected open arc of length at most pi: it is an intersection of open semicircles; choose one inequality and unwrap its open semicircle, inside which every other semicircle intersects in an interval (or the empty set). Distinct N(p) are disjoint. Diameter vectors with starting site p therefore occur in one consecutive cyclic block, also in any subset of V. For the ending sites apply the same argument to -v. These observations need neither generic position nor a nondegenerate convex hull.

A useful independent consequence: for ANY subset B of sites, the number of oriented diameter pairs with both endpoints in B is at most 2|B|. Indeed, order those vectors cyclically. If their number M>=2, each of the M outgoing transitions changes at least one endpoint, because pairs are distinct. The number of start changes is at most the number of distinct starting sites, by cyclic contiguity, and analogously for end changes. Thus M<=2|B|. If M<=1 the same conclusion is immediate (in fact the full induced family is symmetric). This proves the planar diameter edge bound on the induced graph without assuming any bound on degrees.

## 2. One-sided approximate lattice endpoints and a free exceptional set

Suppose the original diameter endpoints outside B are each within epsilon of a point of one of K translated rank-two lattices of minimum distance >=1, with 0<=epsilon<=1/16 and K>=1. Assign a definite grain and approximating point to each such site. Only B intersected with the diameter endpoints matters, so assume B consists of those exceptional endpoints. Let b=|B|.

Count first the M oriented pairs starting in B and ending outside B. For each (p,i), p in B, i a grain label, order all such displacement vectors starting at p and ending in grain i along the arc N(p), using its unwrapped angle. In each nonempty group designate the last vector a tail (at most Kb tails in total). The other vectors have a successor in their group. Fix 1<=L<=D. A gap is long if its circular arc length on the radius-D circle exceeds L. For each fixed i, the sum of arc lengths of all within-group gaps is at most 2*pi*D: the groups are contained in the pairwise disjoint normal cones N(p), and within each cone successive gaps have disjoint interiors. Thus at most 2*pi*K*D/L gaps are long.

For a short gap v=p-q to w=p-r, its chord w-v=q-r has norm in [1,L]. Let Q,R be the approximate sites of q,r in grain i. Then z=Q-R belongs to the underlying lattice and differs from w-v by at most 2epsilon. In particular z is nonzero and |z|<=L+1. Its angle from the chord direction is at most 4epsilon/|z| (positive scalar product, sine <=2epsilon/|z|, arcsin bound). The starting positive tangent of the diameter circle differs from the chord direction by at most L/(2D). For fixed i and z, ALL starting vectors across ALL exceptional centers p therefore belong to a single angular arc of half-width L/(2D)+4epsilon/|z| about z's direction, regardless of the number of groups. Since the original oriented vectors are 1-separated, at most L+1+8epsilon D/|z| such starts occur.

The disk-packing and dyadic counts of ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md give at most 25L^2 possible nonzero z and sum 1/|z|<=100L. Summing over z and then i, adding long gaps and tails, proves
    M <= Kb + K(2*pi*D/L + 50L^3 + 800epsilon D L).       (1)

Choose L=D^(1/4) for epsilon=0, and L=min(D^(1/4),epsilon^(-1/2)) otherwise. Then
    M <= Kb + C_1 K D (D^(-1/4)+sqrt(epsilon)),            (2)
where C_1=2*pi+850 suffices. In particular, even a single exceptional site with very high diameter degree cannot be responsible for a positive linear proportion of all diameters if its partners are close to boundedly many increasingly accurate separated lattice grains. Equation (2) does not assume a bounded maximum diameter degree or bound the angular size of individual exceptional normal cones.

## 3. Consequence: a linear number of exceptional terminals is necessary

Count all oriented diameter pairs, with total m. For both endpoints outside B, equation (3) of ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md bounds their number by C_2 K^2 D (D^(-1/6)+epsilon^(1/5)), C_2=2*pi+21250. This equation applies to any selected subset of diameter pairs. For exactly one endpoint in B, the orientation-reversal bijection counts exactly 2M. For both endpoints in B, section 1 bounds their number by 2b. Hence
    m <= 2(K+1)b
       + 2 C_1 K D (D^(-1/4)+sqrt(epsilon))
       + C_2 K^2 D (D^(-1/6)+epsilon^(1/5)).              (3)

For an ORIGINAL triangle-free global optimizer with at least 3 sites, the verified chord-count result gives m>=2D. Therefore
    b/D >= [1 - C_1 K (D^(-1/4)+sqrt(epsilon))
               - (C_2/2) K^2 (D^(-1/6)+epsilon^(1/5))]/(K+1).

For fixed K and epsilon=o(1), along any sequence of such optimizers with D tending to infinity, liminf b/D >= 1/(K+1). In particular, if all but o(D) distinct original diameter endpoints belong to boundedly many such approximate lattice grains, sufficiently large original optimizers must contain an EXACT unit equilateral triangle. Unlike a hypothesis about the fraction of diameter PAIRS whose two endpoints are good, this hypothesis counts only distinct SITES; it makes no assumption on their diameter degrees. The full cardinality n tends to infinity only if D does, by half-unit disk packing.

The preceding result also rules out a proposed counterexample built by attaching o(D) arbitrarily placed diameter terminals to a bounded-grain approximate skeleton, without needing to know how many edges each exceptional terminal supports. It does not rule out O(D) exceptional terminals, which could include the entire hull. In particular, existing interior rhombic-grid approximation does not establish its boundary hypothesis. Neither the original nonunit matching nor the unrestricted target is solved. No new optimizer, native acceptance, or upstream proof is claimed.
