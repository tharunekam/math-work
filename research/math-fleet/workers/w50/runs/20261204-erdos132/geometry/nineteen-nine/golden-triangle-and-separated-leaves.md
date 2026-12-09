# At and above the golden ratio: equilateral diameter triangles and separated leaves

The earlier archive ../golden-ratio-diameter-triangle.md proves the penultimate distance itself rare in the triangle case. ../two-diameter-leaf-isolate-region.md establishes the exact isolate-region diameter; ../diameter-gap-star/two-leaf-all-orders.md and all-configurations-above-root-two.md already cover the full ratio range here. The enclosures below give an alternative coordinate argument.

Write φ=(1+√5)/2 and normalize the second-largest distance to one. The following two cases give two rare distances for every n≥5. They complement the unrestricted result for D≥√3.

## A diameter triangle with a common attachment site

Suppose the nonisolated diameter graph comprises an equilateral triangle o,b,c of side D≥φ and possibly leaves attached only to o. Put P equal to the sites at distance D from o and put U=A minus (P union {o}). The three unit disks centered at o,b,c contain U. Write O for the circumcenter and R=D/√3. For any z in U, one of the three radius vectors of that equilateral triangle makes an angle of at least 120 degrees with z−O. Expanding the squared distance to this vertex gives

    1 ≥ |z−O|² + R |z−O| + R².

In particular U is empty if D>√3. Otherwise its diameter is at most sqrt(4−D²)−D/√3. This is strictly less than D−1 throughout D≥φ: already D>8/5 gives sqrt(4−D²)<6/5, D/√3>4/5 and D−1>3/5. Every distance between U and a diameter endpoint is at least D−1, by using a diameter neighbor of that endpoint and the triangle inequality.

If U has two or more sites, take its positive diameter d. No pair across U and the diameter endpoints realizes d. The pairs within U contribute at most |U| by the planar diameter bound. Among the sites of P there are at most |P| pairs of any fixed positive chord length; from each site at most two sites are on that chord. Distances from o to P are D. Thus d and D are rare. If U is empty, the same circle count applies to the penultimate distance.

For U={u}, any realized distance d distinct from D and |o−u| occurs at most |P|+2=n times: at most |P| circle chords and at most two intersections of the D-circle with the d-circle centered at u. Such a d exists. Otherwise all three distances from u to o,b,c equal the same penultimate length 1, so u=O and D=√3. Since n≥5 there is a pendant x. With o as origin, u=(b+c)/3 and 3|x−u|²=|x−b|²+|x−c|²≤2. This gives a realized length strictly below 1, a contradiction.

## Exactly two diameter leaves at unit separation

Suppose oa and ob are the only diameters, |a−b|=1 and φ<D≤√3. Put a=(−1/2,0), b=(1/2,0), o=(0,h) with h²=D²−1/4. Every remaining site lies in the intersection of the three closed unit disks. Write δ=sqrt(1−D²/4)/D. The right-hand intersection of the unit disks about o and a is (t,v) with

    t = hδ−1/4,       v = (h−δ)/2.

These follow from the midpoint and perpendicular bisector of oa. In this range h>3/2, δ<1/2, and t>0 (the formula below gives 2t≥sqrt(11/12)−1/2>0 at D=√3). Thus v>1/2, and the circle about a gives v<√3/2.

The entire three-disk intersection lies in the disk of radius t centered at (0,v). Reflect to x≥0. At heights y≤v the disk about o gives x²+(y−v)²≤t²+2(h−v)(y−v)≤t². At heights y≥v the disk about a gives x≤sqrt(1−y²)−1/2 and y≤√3/2. Consequently x²+(y−v)² is bounded by 5/4+v²−sqrt(1−y²)−2vy, a convex function of y. At y=v the bound is t². At y=√3/2 it equals (√3/2−v)²≤t²: indeed sqrt(1−v²)+v≥(1+√3)/2 for 1/2≤v≤√3/2, by concavity or by squaring. This proves the enclosure.

Its diameter is at most 2t=sqrt(17/4−D²−1/D²)−1/2, strictly decreasing for D>1. At φ, the identity φ²+φ⁻²=3 gives 2t=φ−1. Therefore at D>φ the diameter of the remaining sites is strictly smaller than D−1, whereas all their distances to o,a,b are at least D−1. Since n≥5 at least two sites remain, and their positive diameter is rare by the planar diameter bound. It is distinct from D and the internal endpoint distance 1. The known √3 result covers larger D.

For D>φ, the diameter graph is a star or the triangle with common attachment. The triangle case is now covered, as are all stars with at least three leaves and all two-leaf stars whose leaves realize the penultimate distance. The local arguments in this note leave the single-diameter and shorter-leaf-separation cases to the earlier all-orders proof.
