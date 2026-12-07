# Three new one-polygon spoke lengths for every m ≥ 13

Let H=μ_m, with |w|=1 and w²∉H. For every p≠0 with |p|≠1, at least three distinct distances from p to H lie outside the old internal and cross distance palette of H∪wH. No distances from p to the second polygon are assumed. The uniform threshold 13 is sharp.

If at most two labels were new, their circles centred at p would cover at most four sites of H. Mark four distinct sites containing all of them. Every other site has either an internal label or a cross label. For every k≥2 coprime to m the two comparisons cover at most 2k and 4k sites respectively (coprime-diamond.md, ab582131fe009571b6339e256600aeaef7ab80ff). Thus m≤6k+4. If 7∤m choose k=7; if m=7t>70, at least one of t±1 is ≥2 and coprime to 7t. This gives the absolute cutoff m≤70. Exact integer checking then leaves 13, 14, 15, 16, 18, 20, 22, 24, 30 for m≥13.

The first-cross normalization, changed primitive step, and hole argument are proved in the two-fresh-spoke-lengths packet. Here the four holes can be normalized to 0<a<b<c<m along with site 0. For any cross site i outside them and any primitive step d, if i+d and i+2d are both outside the holes, their old labels specify a row. That row is either immediately impossible or its chosen fourth sites must all be holes; each fourth site separately excludes all possible old labels. The cyclic checker records the possibilities for every i,d and every actual four-hole set. The maximum number of internal-hit sites comes from a complete exact three-anchor enumeration over the mth cyclotomic integers. A noncentral observer yielding three or more internal spokes can be rotated so its first internal site is 1, its next two sites and their three labels determine p and its conjugate linearly. All original metric equations are then tested. Even when there is no triple, the maximum is bounded by two. Complete normalized mask digests and individual computation counts are recorded.

| m | Upper internal hits | Possible cross sites | Both bounds plus four holes |
|---:|---:|---:|---:|
| 13 | 2 | 5 | 11 |
| 14 | 4 | 4 | 12 |
| 15 | 4 | 3 | 11 |
| 16 | 3 | 5 | 12 |
| 18 | 6 | 5 | 15 |
| 20 | 5 | 8 | 17 |
| 22 | 3 | 0 | 7 |
| 24 | 8 | 6 | 18 |
| 30 | 9 | 3 | 16 |

Each last entry is strictly smaller than m. The complete finite input contains 7,901 normalized triples, 7,801 selected sites individually covering all 258,004 old-hue equations, and 9,729 distinct normalized four-hole sets. There are 64,233 newly required signed characteristic-zero Bézout identities; all are paired with direct Sylvester determinants. Older identities are bound to the preceding immutable tables. The formulas and programs are replayable from Git. The finite arithmetic has been executed; stock Lean gates have separate status.

For sharpness use ζ=e^{iπ/6} and p=((1+√3)+i(√3−1))/2. Take unit w with Re w=(√3−2)/2. In order 0,…,11 its squared spokes to the dodecagon are 2−√3,2−√3,1,4−√3,2+√3,5,4+√3,4+√3,5,2+√3,4−√3,1. The three values 2−√3,1,2+√3 are old internal squared chords, and 4−√3 is |1−w|². The exactly two other values exceed 4. The trace T₂₄(√3−2)−2 equals 3809341209600−2199324172800√3 and has nonzero norm −30421647360000, so w²∉μ₁₂. The accompanying Lean source encodes the exact squared spectrum, the noncentral/off-unit observer, phase exclusion, and both witnessed extremes.

Run `node verify.mjs ORDER` in this directory. The preceding sibling arithmetic packets supply the common signed verifier and exact internal-site enumerator. The native `FourMissingGrid` and `FourMissingOrders` certify the pure cyclic bound, and `DodecagonSpokeSharpness` checks the explicit extremizer independently.
