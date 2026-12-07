# Counting the edges needed to make a marked polygon chord frequent

Let a finite set of (n) distinct planar sites contain (j≥5) marked sites in one regular (q)-gon, at any position or scale. Let (R) count positive distances supported on between one and (n) unordered pairs, and let ℓ count the distinct positive distances of the marked sites. Then

* for odd (q), (R≥(j−1)/2−16n/j),
* for every (q), (R≥(j−1)/2−88n/j).

Thus (j/√n→∞) gives (R≥(1−o(1))j/2). If (R≤1), the necessary population is at least ((1/20−o(1))j²) for odd (q) and ((1/114−o(1))j²) without an order restriction. All constants are absolute. These statements permit a sparse marked subset and arbitrary unmarked sites.

## A bound linear in the number of occupied classes

Normalize the circumcircle to the unit circle, and put (G=μ_q). The actual unit-circle set (U) can include sites outside (G). Put (k=n−|U|), let (c∈{0,1}) record whether the center is present, and let (X) be the (k−c) noncentral sites off the unit circle. Write (g) for the number of occupied noncentral dihedral classes for multiplication by (G) and conjugation. There are at most (2g−1) occupied ordinary rotation cosets because the marked class (G) itself is a single ordinary coset.

An old chord means a positive distance realized in the marked subset. Suppose that from any (x∈X), in any particular ordinary rotation coset, at most (L) *sites* are at an old chord distance from (x), over all old lengths together. Put (M=L(2g−1)). Then
[
             ℓ≤R+M+1.                                               (1)
]
In fact with no center one may replace (M+1) by (M−1), provided (L≥1).

To prove this, remove the possible unit distance from the old palette if the center is present. At each remaining old length the unit-circle edges have degree at most two, hence there are at most (|U|) such edges. Each frequent length therefore needs at least (k+1) further unordered edges. Any such edge has an endpoint in (X). This includes edges from the center because its unit-circle edges all had the discarded distance. Assign each edge once to an actual endpoint in (X), choosing either one when both qualify. Each assigned site receives at most (M+c) edges, with at most one coming from the center. For (P) frequent remaining old values this gives (P(k+1)≤(k−c)(M+c)). If (c=0) this implies (P<M); if (c=1) it implies (P≤M). Reinstate the possible exceptional distance. This is where the edge count gains a full power of (g) compared with counting touched banks.

## One fixed site versus one coset

For odd (q), the W50 trace-doubling quartic gives (L=4). Indeed, as the target moves through its coset, it has one offset (x∈G) for each target site. At an old hit the trace has the form (y+y^{-1}=a+bx+d/x) for (y∈G). The coefficient of degree three in the cleared quartic is (2ab) when (a≠0). At (a=0), the central coefficient is (2bd−2), nonzero because one radius is different from one. Thus at most four offsets, including accidental equal-length spokes. For any (q) coprime to (e≥2) the earlier degree-(2e) result similarly gives (L=2e).

For all orders, take (L=23). The Laurent curve has Newton polygon the diamond of area two. A torsion translate of a positive-dimensional subtorus would force (a=0) and (bd=1) by inspecting the coefficients after the one-variable substitution. In squared radii this would give (r²+s²=2), (r²s²=1), hence (r=s=1), impossible here. Beukers and Smyth then give at most 44 ordered torsion pairs. Each of the (H) hit target sites contributes two inverse old directions, except at the positive diameter value where there is only one. At most two sites in the target coset are at the diameter distance, since the target circle and the circle about the noncentral observer have different centers. Therefore (2H−2≤44). The numerical value 23 bounds sites, which is the incidence input required in (1).

Sources for the torsion estimate and the earlier field argument are [Beukers and Smyth, Cyclotomic points on curves, §4](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf) and the W50 file `certificates/odd-torsion-density/COPRIME_DENSITY.md` at `ee4eab3028e497b68f1bcab1a945b3947add0a9e`. The old squared-chord, representative-energy, and dihedral-coset ingredients are shared with that work. Inequality (1) uses the number of edges required at every frequent old length.

## Combining the two counts

Let (D) count all positive distances in the full set, (Z=D+1), (t=n/j), and (u=g−1). The existing representative-row estimate gives (j²g≤Z(2j+Cu)), with (C=8) for odd orders, (C=44) for arbitrary orders, and (C=4e) when using a coprime power. Within a representative row each value has at most two sites. Between representatives the ordered collision count has the indicated bound. The extra value allows zero. The elementary frequency budget gives (D<R+⌊n/2⌋), since each of the (D−R) frequent labels consumes at least (n+1) of the (n(n−1)/2) available pairs.

Assume (R<(j−1)/2), since otherwise both uniform conclusions hold. Thus (Z≤(n+j)/2), and expansion in (u) gives
[
                 ju≤tj+(C/2)(t+1)u.
]
For (j≥2C(t+1)), (u≤4t/3). Inequality (1) yields (ℓ−R≤(8L/3)t+L+1). For (j<2C(t+1)), the target ((j−1)/2<C(t+1)≤2Ct) already. Since (ℓ≥(j−1)/2) by the two-neighbor bound at one marked vertex, the constants 16 and 88 follow. For odd order, (8L/3+L+1=47/3≤16); for every order (8L/3+L+1=256/3≤88). The argument applies with (4e,2e) as well, giving constant (8e).

For an explicit two-rare criterion choose (g_0=max(1,⌈(ℓ+L−2)/(2L)⌉)), which is necessary under (R≤1) by (1). When (2j≥C), the quotient (g/(2j+C(g−1))) increases in (g). Thus a one-rare configuration must satisfy
[
 n≥2⌈j²g_0/(2j+C(g_0−1))⌉−2.
]
With just (ℓ≥(j−1)/2) this yields asymptotic coefficient (2/(8L+C)), respectively (1/20) and (1/114). If (ℓ≥j−1), it yields (2/(4L+C)), including (1/12) for odd order.

The actual old palette can give more. If (j²≥2CZ), then (g≤4Z/j≤4(R+n/2)/j), so (1) implies ((j+8L)R≥j(ℓ−1)−4Ln). In the complementary case (R>j²/(2C)−n/2). Combining them gives
[
 R≥\min\left(\frac{j(ℓ−1)−4Ln}{j+8L},\frac{j²}{2C}−\frac n2\right).
]

These are proved geometric estimates under the stated marked-set hypotheses. A stock Lean receipt for their full physical chain and a solution of the unrestricted question remain separate.