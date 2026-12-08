# Circle size controlled by the number of distinct distances

Let A be a finite planar set, let d be its total number of distinct positive Euclidean distances, and let B consist of b of its sites on a fixed circle of positive radius centered at o. If there is a site p off this circle with p≠o, then

    3b ≤ 4d + 4.

Consequently, if 3b>4d+4, the whole configuration is contained in that same circle together with its center. At least d−1 distances are rare. In particular there are at least two rare distances whenever |A|≥5 and 3b>4d+4. The subcase d≤2 has at most six sites since a circle with d distances has at most 2d+1 sites; it is covered by the verified five- and six-site statements.

This argument counts distance *values*. It imposes no threshold on b as a fraction of |A|, and allows any number of sites outside the chosen subset B.

## The circular directions

Apply a similarity sending the circle to the complex unit circle and identify B with its directions. Write U=B/B and h=|U|. The case b≤2 is immediate, so suppose b≥3. For a given positive chord length there are at most two ratios (each the inverse of the other), and the identity ratio gives the zero chord. Thus h≤2d+1. If 2h≥3b then 3b≤4d+2 already. Otherwise, for every u∈U the row N(u)=|{z∈B:uz∈B}| is at least 2b−h>b/2: use the intersection of B/a and B/b' inside U for u=a/b'. For u,v∈U the rows for u and v⁻¹ intersect. There is z∈B with uz,v⁻¹z∈B, hence uv=(uz)/(v⁻¹z)∈U. Inverses and the identity also belong to U. Thus U is a finite subgroup of the unit circle, and B lies in a rotated regular h-gon with exactly t=h−b omitted vertices. Since U is the realized quotient set, precisely m=⌊h/2⌋ positive host chord lengths occur already among the sites of B.

If p is not on a reflection axis of the host, all b distances from p to B are distinct. This gives b≤d. It remains to consider p on a reflection axis.

## The three axis types

Write f for the number of host vertices on the axis, and let J count the distinct p-to-host distances absent from the full positive chord spectrum of the regular host. The previously proved signed-spoke polynomial bound gives h≤4J+4 for an even edge axis (f=0), h≤4J+1 for an odd host (f=1), and h≤4J for an even vertex axis (f=2). The point p lies off the host circle, so every spoke has positive length. [Signed-spoke proof](https://github.com/tharunekam/math-work/blob/8ca6993a9a006f69b544e6b4b966c69638c7241c/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/circle-with-outliers.md)

All non-fixed vertices occur in reflection pairs with equal distances to p. A deleted distance value must have lost its entire fiber. At most f fibers can be singletons, and the others have two vertices. Deleting t vertices therefore removes at most ⌊(t+f)/2⌋ values. At most d−m new values survive because every positive host chord length already occurs in B. Hence

    J ≤ d − m + ⌊(t+f)/2⌋.

For either even axis, substitution into the corresponding signed-spoke bound gives h+2b≤4d+4. For the odd axis it gives h+2b≤4d+3 when t is even and h+2b≤4d+5 when t is odd. In the latter case t≥1, hence 3b=(h+2b)−t≤4d+4 as well.

Finally, if all sites lie on the circle or at its center, a distance other than the radius has degree at most two on the circular sites and no additional center spokes. Its unordered multiplicity is at most their number, and hence at most |A|.

## Relation to the diameter work and verification

The files one-interior-even.md and one-exception-moments.md give independent routes to a diameter-endpoint family for which NearConvexDiameterSites.two_rare_one_diameter_free already supplies a classification-based Lean source. The present circle bound is a different, quantitative conclusion under a condition on d. The prior two-thirds circle bound uses |A| as its parameter. The new numerical inequality and the signed-spoke and group-to-circle imports carry separate verification records.