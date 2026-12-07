# New spoke lengths for two complete regular polygons

Let H be the complex mth roots of unity, let |w|=1 with w²∉H, and let p be a noncentral observer off the unit circle. Let E be the number of distinct distances from p to H∪wH outside the set of all nonzero distances within H∪wH.

## The physical count

For any two unit points a,b there is an exact identity

$
 ((|p-b|^2-|p-a|^2)ab)=(a-b)(ab\bar p-p).
$

Consequently an equality between different spokes forces ab=p/\bar p. The possible products from a within-H, within-wH, or between-cosets collision lie in the three pairwise disjoint cosets H, w²H, wH. For two internal repetitions the mth powers would give both p^m=\bar p^m and p^m=w^(2m)\bar p^m, impossible. At least one polygon therefore contributes m distinct spoke lengths. A cross collision forces p^m=w^m\bar p^m; conversely this identity makes the reflection a↦p/(a\bar p) a bijection between the two polygons and matches all their spoke lengths. Off this cross bisector the two palettes are disjoint.

For each k≥2 coprime to m, at most 2k of the sites from either polygon have an old internal distance, and at most 4k of its sites have an old cross distance. Apply the unequal-radius comparison of our collaborator at [coprime-diamond.md](https://github.com/tharunekam/math-work/blob/ab582131fe009571b6339e256600aeaef7ab80ff/research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/polygon/coprime-diamond.md) after a unit rotation if using wH. Explicitly, rotation by w⁻¹ sends the two polygons to H and w⁻¹H. The cross palette is unchanged since complex conjugation carries w⁻¹H to wH. On the injective observer bank the m−6k unmatched sites give m−6k distinct new labels. Thus E≥m−6k. The all-order 44-point bound in the same geometric comparison gives ≤23 internal (only the antipodal target is unpaired and has at most two matching observer sites) and ≤44 cross hits, hence E≥m−67. Odd m gives E≥m−12.

If p is off all cross bisectors, the palettes are disjoint and the other polygon contributes at least ⌈m/2⌉ distinct labels: each of its fibers has size at most two. At most 134 of the union's labels can be old, giving E≥m+⌈m/2⌉−134. Every phase has a noncentral nongrid observer on a cross bisector, for instance 1+w rescaled by a positive real to avoid norm one. Its two spoke palettes coincide and have precisely m total values. Thus m−67≤min E≤m at every order, and every minimizer is a cross-bisector observer when m≥269. All these bounds concern genuine distinct lengths.

## Three old labels at all multiples of six

For 6|m take p=1+w. It has nonzero norm different from one, since w=-1 or w=e^(±2πi/3) would force w∈H. Its reflection pairs H and wH, leaving m spoke lengths. At the site 1, the spoke has length 1, an old internal distance. At ε=e^(±πi/3) the spoke lengths are |w−(ε−1)|, and ε−1 lies in H. These two old cross distances are distinct; their equality would place w on a symmetry axis and force w²∈H. Neither equals 1, since an equilateral triangle based at the origin then gives w∈H. This proves E≤m−3 for this observer for every allowed relative phase.

For w transcendental over ℚ(H), these are exactly the three coincidences. For v∈H the old comparison replaces |1+w−v|² by the Laurent polynomial 1+|1−v|²+w(1−\bar v)+(1−v)/w. It can be an internal constant only when v=1; it can equal the cross polynomial 2−w\bar h−h/w only when v−1=h∈H. The unit-circle triangle forces precisely the two ε above. At orders without a sixth root these Laurent identities produce no old labels for this particular observer. In either case there are infinitely many eligible transcendental phases.

## Verification

`UnitSpokeReflection.lean` proves the distance identity, finite fiber bound, marking of missing sites, at-least-one-injective-bank and between-bank reflection criteria, exact m-spoke construction, and an explicit physical fresh-label bound parameterized by an old-site count. Its native check uses stock Lean 4.33.1 and the pinned Mathlib dependency graph. The numerical values 6k and 67 above use the independent coprime and uniform incidence theorems. Their formal transfer remains separate from the generic bound.

`verify.mjs` checks 132 exact coordinate examples at orders 3 through 35. It forms the entire squared-distance spectra in ℤ[ζ_(4m)], with the four observers 2(1+w), 2, 2w, and 2+w. No tolerance or floating-point angle evaluation enters the counts. The hashes and rows are in `reflection.json`.
