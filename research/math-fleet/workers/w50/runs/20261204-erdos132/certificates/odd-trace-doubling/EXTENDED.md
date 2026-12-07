# Odd regular polygons and two rare distances through 3q−13 sites

Let q=2m+1 with m≥8. A finite planar set S contains the vertices of a regular q-gon and its center. With similarities normalized, write the vertices as G=μ_q. An observed length is rare if it occurs on at most |S| unordered pairs of distinct sites.

**Theorem.** If |S|≤3q−13, at least two lengths are rare. Without a size hypothesis, if the number D of observed positive lengths is at most 3m−6, every point of S outside the center and G belongs to one signed orbit bG, with b real, and |S|≤2q+1. When an outsider is present at least m−5 lengths are rare under that cap. The cardinal bound is attained by a regular 2q-gon together with its center.

The field argument and its four-spoke cutoff are in the accompanying trace-doubling proof. Here are the counts needed for the enlarged interval.

1. G and its center occupy m+1 old positive lengths. Chords of odd order never have radius one, since a sixth root of unity is required for a unit chord. Any off-axis point sees q distinct spokes. At most four of these are old polygon chords and at most one more is the radius. For a unit point outside G no spoke is an old chord. An off-axis point thus needs at least 2m−4 new labels.
2. An axial point has form bρ with ρ in G and b real, nonzero, b≠1. All m+1 labels in its radial row are realized against G. The row is the affine image 1+b²−bT of the real trace set T. It has at most two labels in common with the old chord row 2−T and at most one other old label. Rows corresponding to distinct b,c have at most two common labels. Two distinct rows therefore need at least 2(m−2)−2=2m−6 new labels.
3. Under D≤3m−6, only 2m−7 new labels are available. Every outsider belongs to one bG. For its row, remove the old chord row, the internal chord row b²(2−T), and the two center lengths (squared radii 1,b²). The two affine overlaps cost at most two each. At least m−5 row labels survive, even when the two internal chord rows coincide. These edges have one endpoint on each grid. A noncentral observer sees a fixed distance on the original circle at most twice. If k outsiders occur there are at most 2k unordered pairs of each surviving length, and 2k≤|S| as k≤q. If the core is the entire set, every positive polygon chord is rare.
4. If fewer than two lengths are rare then D≤⌊|S|/2⌋, by counting unordered pairs. Through 6m−11 points the cap applies. At the last even population 6m−10, the only case outside the cap has D=3m−5. Equality forces one length to be a singleton and all others to have multiplicity |S|+1. Every core length repeats by rotation, so one endpoint of the singleton lies outside the original core. Deleting it gives 6m−11 points with D≤3m−6, hence at most 4m+3 points. This is impossible for m≥8.

For m=8 this gives 38 sites. For m=9 it gives 44, improving the earlier 42-site bound. The five smaller odd orders 5 through 13 and q=15 are covered through 2q+4 by the separate exact finite reductions. All results are for the stated regular marked core. No condition in the original unrestricted problem has been discharged by a conditional statement.

## Verification

The ordinary proof is complete. The candidate Lean modules and workflow verify the complex plane, the cyclotomic action, the signed orbit, and the original canonical Euclidean rare-distance operator. Native exit statuses and complete axiom reports must be recorded from their matching immutable source. A workflow dispatch alone supplies no kernel result.
