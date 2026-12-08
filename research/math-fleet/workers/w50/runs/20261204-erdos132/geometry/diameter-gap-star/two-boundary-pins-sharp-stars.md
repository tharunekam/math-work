# Two boundary contacts per diameter endpoint in the two-star equality cases

Let the second distance have length one and multiplicity m, and let D>1 be the diameter with multiplicity d. For two disconnected diameter stars or two stars joined by their inter-hub diameter, assume the sharp two-cover equality d+m=n+8 and m>n. This implies d≤7. In the range 1<D<√2, there is a realized length e<1 with the bounds below. The statements allow arbitrarily asymmetric leaf angles.

| Diameter graph on its incident sites | Number h of incident sites | Bound for the multiplicity of e |
|---|---:|---:|
| Two disconnected stars | d+2 | 3d+12 ≤ 33 |
| Two stars joined by an inter-hub diameter | d+1 | 3d+9 ≤ 30 |

The geometric hypotheses from [the sharp two-cover proof](sharp-two-cover-finite-cutoffs.md) are that every ordinary site belongs to the boundary of the intersection K of the six effective diameter-endpoint unit disks, K has a realized diameter e<1, and the ordinary e-diameters have endpoints among at most six occupied switches. The sharp proof also verifies these facts in the presence of a defining disk with a singleton contact. There are at most six ordinary e-pairs by the planar diameter bound. Among the h incident sites the subdiameter degree-two lemma gives at most h e-pairs. We prove below that the remaining mixed pairs number at most 2h.

## Angular criterion for simultaneous disk constraints

Let K be an intersection of finitely many closed unit disks, of diameter e with 0<e<1. Fix a point p. Define

    ρ(e) = (√(4−e²)−√3 e)/2 ≤ (2/√3)(1−e).

Rationalizing gives the inequality since √(4−e²)≥√3. Suppose p has a mate a at distance D>1 such that K lies in the unit disk about a. Assume each defining center q satisfies one of the following:

- q=p.
- |q−p|>ρ(e).
- q is on the same circle of radius D about a as p.

Then the circle of radius e centered at p has at most two points on the boundary of K.

Indeed, all points of this circle in K have mutual distances at most e, hence their directions from p fit in a closed arc of width at most π/3. To see this, choose one direction as zero, put every other direction in [−π/3,π/3], and use the pairwise distance condition for the smallest and largest angles. Compactness gives the two extremes; zero or one direction is immediate. The whole angular interval between them belongs to the open inward hemisphere u·(a−p)>0, since at either endpoint |p+eu−a|≤1 gives 2e u·(a−p)≥D²+e²−1>0.

For s=|q−p|>0 the directions breaking q's constraint form an open arc centered at (p−q)/s, specified by the strict inequality

    u·(p−q)/s > (1−e²−s²)/(2es).

If s>ρ(e), this excluded arc has width greater than π/3 whenever it is a proper open arc. In particular, no point in the interior of the interval between the feasible extremes can be excluded: exiting and re-entering this constraint would fit the whole excluded arc into an interval of width at most π/3. The strict inequality s>ρ(e)>1−e also rules out a single internal tangency of the small circle inside the defining disk. External tangency gives at most one feasible point. If instead |q−a|=|p−a|=D and q≠p, then

    (p−q)·(a−p) = −|p−q|²/2 < 0.

Its excluded-arc center lies outside the inward hemisphere. It cannot support a forbidden component between two feasible extremes; any such component would include its own central direction. A possible internal tangency is at that same excluded-arc center, also outside the interval. The case q=p is strict everywhere because e<1. Thus every intermediate direction is strictly feasible for every disk, and any point on the boundary of K on this circle must be one of the two extremes.

## Disconnected stars

Use the coordinates and normalization of [the seven-diameter geometry](seven-diameters-two-disjoint-stars.md). Put a=(0,0), c=(1,0), w²=D²−1, 0<w<1. All a-leaves have the form D(cos θ,sin θ) with π/3−λ≤θ≤λ, where λ=arccos(D/2)<π/3. The c-leaves are their reflected angular family, with independent angles in the same interval. Their two high leaves u,v at angle λ have horizontal separation w². Distance between leaves of opposite families decreases strictly in each angle, as shown in the preceding proof, so every opposite-family separation is at least w². The separation between a leaf and the other hub is at least D−1 by the reverse triangle inequality.

The occupied vertical switches from [the cutoff proof](seven-diameters-finite-cutoff.md) are x=(1/2,√3/2) and y=(1/2,H−√(1−w⁴/4)) with H=√(3+2w²−w⁴)/2. Hence

    1−e ≤ H−√3/2 + 1−√(1−w⁴/4)
        ≤ (2w²−w⁴)/(4√3) + w⁴/(4(1+√3/2))
        ≤ w²/(2√3).

Here H≥√3/2 and 1+√3/2>√3. Consequently ρ(e)≤w²/3<D−1 because D+1<3; also ρ(e)<w². For p on the a-leaf arc use the a disk as the mate disk. Centers on that same leaf circle satisfy the angular criterion directly. The other hub and all opposite-family leaves satisfy its separation condition, as does a itself. Reflect for a c-leaf. If p is a hub use either of its extreme diameter mates belonging to the effective centers. All distinct center separations from that hub are at least min(1,D−1)>ρ(e). This proves the two-contact bound at every incident site.

## Joined stars

Put a=(0,0) and c=(D,0). Write t=(D²−1)/(2D), X=√(1−D²/4) and H=√(1−1/(4D²)). The [sharp joined-star proof](sharp-two-cover-finite-cutoffs.md) gives occupied axial switches at heights X and H−√(1−t²), and high leaves whose horizontal separation is 2t. Opposite-family separations reach their minimum at these high leaves by strict angular monotonicity. Each hub can itself be viewed as the angle-zero leaf of the opposite hub; the monotonicity extends to those endpoints by continuity.

Since H,X≥1/√2 and D,D⁻¹≤√2,

    H−X = t(D+D⁻¹)/(2(H+X)) ≤ t.
    1−e ≤ H−X + 1−√(1−t²) ≤ t+t² < 3t/2.

In particular ρ(e)<√3 t<2t. For any p on one D-circle, take that circle's center to be its mate. The other hub on this same circle needs no separation bound. Opposite leaf centers are at least 2t away, and the mate is at distance D. The angular criterion again gives at most two mixed contacts.

## Consequences for order

The diameter D itself always occurs at most n times. The additional e supplied here occurs at most n times as soon as n≥33 in the disconnected case, or n≥30 in the joined case. The existing large-gap theorem handles D≥√2. In the disconnected case with symmetric low leaf angles, the [exact seventeen-length certificate](symmetric-sharp-stars-seventeen-lengths.md) already rules out a counterexample for n≤34, closing that sharp symmetric family at every order. No assumption of equal low angles enters the new bounds themselves. This is a geometric proof with an elementary arc argument; no native Lean receipt is asserted for this file.
