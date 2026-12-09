# Diameter endpoints near arbitrary lattice patches

Let A be a unit-separated, triangle-free global minimizer of diameter D with at least three sites. Write P for the oriented vectors of its original diameter chords. Then |P|≥2D; each vector determines its endpoints, and P itself is one-separated. Fix any k one-separated lattice translates in the plane. The lattices may be rotated independently. Let Q consist of the vectors whose two endpoints both lie within ε of this union. Assign each covered endpoint a nearby lattice site and one lattice containing it. Use the ordered pair of endpoint labels to color Q, with at most m=k² colors.

Choose an arc-length parameter L≥1, and suppose 0≤ε≤1/16 and D≥4(L+1). Let F be the set of lattice increments of norm at most L+2ε from the k lattices. The half-disk packing argument gives |F|≤k(2L+2)². Thus H=F−F has size at most K=k²(2L+2)⁴. If x,y∈Q have the same color and |x−y|≤L, the contraction estimate for matched endpoints makes each original endpoint displacement at most L. Replacing its endpoints by their assigned lattice points changes it by at most 2ε. Subtracting the two replaced displacements gives a t∈H with |y−x−t|≤η=4ε. Distinct points in P have separation at least one.

## Number of starts near one allowed displacement

For fixed t, consider starts x∈Q for which some y∈Q satisfies 1≤|y−x|≤L and |y−x−t|≤η. If the set is nonempty, 3/4≤|t|≤L+1/4≤D/4. Rotate coordinates so t=(s,0), s=|t|. Write x=(u,v), with u²+v²=D². Since x+t is within η of a point of norm D,

$$
|2su+s^2|=\bigl||x+t|^2-D^2\bigr|\leq\eta(2D+\eta).
$$

Here η≤1/4, D≥4 and s≥3/4, so |u+s/2|≤(3/2)Dη. Also |u|≤s/2+(3/2)Dη≤D/2 and |v|≥D/2. All allowed u lie in an interval of length 3Dη. On each of the two half-planes determined by the sign of v, two allowed starts obey

$$
|v-v'| = |u-u'|\frac{|u+u'|}{|v+v'|}\le |u-u'|.
$$

Their distance is therefore at most 2|u−u'|. Unit separation forces their projected u-coordinates to be at least 1/2 apart. At most 6Dη+1 starts lie in each half-plane. The two sides together contribute at most 12Dη+2 starts for this t, including the case η=0.

## Positive distances from a fixed number of grains

Delete all starts that could participate in such a step for any t∈H. This deletes at most K(48Dε+2) points. Among the remaining points, two of the same color cannot have chord length at most L. Partition the principal arguments into the bins with indices floor((arg+π)D/L). There are at most 2πD/L+1 bins. There is at most one surviving point per color per bin, because each chord is no longer than its argument span times D. Consequently

$$
|Q|\leq k^2(2\pi D/L+1)+K(48D\varepsilon+2).
$$

For an explicit example, take L=13k², D≥max(4(L+1),8K,2k²), and ε≤1/(192K). The sharper bin count from the exact-cover argument is at most D for these parameters. The error term is at most D/2. Thus |Q|≤3D/2, while |P|≥2D. At least D/4 different *unordered* original diameter chords have an endpoint outside those ε-neighborhoods. This result concerns diameter chords, whose multiplicity at a single endpoint can exceed one.

More generally, keep k fixed and let the diameters tend to infinity along any sequence of triangle-free global minimizers. If ε tends to zero, then |Q|/D tends to zero, uniformly over all choices of the k lattice translates. For fixed L the displayed bound gives limsup |Q|/D≤2πk²/L. Let L increase. Since |P|≥2D, the proportion of diameter chords with both endpoints in the shrinking neighborhoods also tends to zero. No rate of convergence of ε is required.

This is a written deduction from the checked chord-count and endpoint-contraction results. The unrestricted Erdős question would require an independent argument that genuine global minimizers cannot have this distribution of diameter endpoints.
