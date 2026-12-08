# Two rare distances with at most three extra sites in an F25 chart

Let S be a finite set of at least five distinct Euclidean points whose coordinate field has a conjugation-stable place with residue F25, above 5, at which physical conjugation acts by Frobenius. Translate and rescale the configuration so its top difference grade is integral with a unit difference. Let s be the number of distinct residue digits, and t=|S|−s. If t≤3, there are at least two positive Euclidean distances occurring on at least one and at most |S| unordered pairs. This includes all possible cardinalities through 28 in this class and allows equilateral triangles and arbitrary absolute ramification.

TWO-EXTRA-ALL.md proves t≤2. Here t=3. The universal five-through-ten theorem disposes of |S|≤10. Thus s≥8 throughout the argument below. The stable-place assumption makes the squared length of every cross-digit pair a unit and the squared length of each same-digit pair a nonunit. No true length occurs in both groups.

## The three diameter pairs

At most six same-digit unordered pairs exist. Each of their realized lengths is rare, so if the diameter is the only rare length then every same-digit pair is a diameter pair. The diameter is always rare in the Euclidean plane. Four mutually equidistant sites cannot lie in this plane. A triangle of diameter edges cannot coexist with another disjoint diameter edge, by Erdos132.TransitiveDiameter.meets_triangle or Erdos132.SparseDiameterCore.no_triangle_and_edge in the finite directory. The only remaining distribution is three distinct doubled digits and all other digits single. Every cross length must have at least s+4 unordered pairs.

With a basis for F25 over F5 write the residue norm as Q(x,y)=x²+2y². Each nonzero norm h=1,2,3,4 has six directions. If the digit support is U and T is the three-element subset of doubled digits, let e_h be the number of h-edges among a single representative of each digit. The actual cross incidence capacity in bank h is
$
E_h=e_h+\sum_{u\in T}\deg_h(u)+\#\{\{u,v\}\subset T:Q(u-v)=h\}.
$
Thus at most floor(E_h/(s+4)) true abundant lengths occupy bank h.

The C++ replay visits every s-element subset and drops previously visited orbits under translations, multiplication by all nonzero residue-field elements, and conjugation. These operations carry norm banks to permuted norm banks, preserve line incidence, and carry the configurations of doubled digits bijectively. Every three-element T in each representative is tested. The following bounds are maxima of the **sum of the four quotas for the same placement**.

| s | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum total quota | 4 | 4 | 5 | 5 | 6 | 6 | 6 | 7 | 8 | 8 | 8 | 9 | 9 | 9 | 9 | 11 | 12 | 12 |

## Eight through eighteen distinct digits

Every norm occurs on eight or more digits: each of the four norm graphs has independence number seven (complements.mjs). With s=8 every bank would consequently have one true length. In particular a bank joining two doubled digits would have one length, which is impossible by the midpoint argument below.

For s=9,11,13,14,15 the complete small-mate theorem in TWO-EXTRA-SITES.md excludes a repeated digit at the respective cross budgets 4,5,6,6,7, regardless of other repeats. For s=16,17,18 the simultaneous capacities allow at most eight cross lengths, while REPEATED-DIGIT-NINTH.md proves that nine are necessary.

For s=10 a counterexample needs at least five cross lengths, and for s=12 it needs at least six, by the same small-mate classification. All norm banks must occur. A quota of one forces every pair in that bank to have the identical physical length. This gives two necessary tests.

* A bank between two doubled digits cannot have quota one. If all four cross distances between two nontrivial doubled segments were equal, each segment would lie on the other's perpendicular bisector. Their midpoints would then coincide. Since 2 is a unit at this place, the midpoint of a same-digit segment reduces to that digit. Distinct residue digits give distinct midpoint residues.
* Fix a doubled digit u. For every other digit v whose bank Q(v−u) has quota one, the representative at v is equidistant to both sites at u, and so lies on their physical perpendicular bisector. Their midpoint also lies on this line and reduces to u. Differences from the midpoint to distinct such representatives are units. The ratio of two parallel such differences is physically real, hence its residue is fixed by Frobenius and belongs to F5. All these residue directions v−u must lie in a common one-dimensional F5 subspace.

On ten digits 5,877 placements reach the required quota, 1,916 pass the doubled-pair test, and zero pass the bisector test. On twelve digits those counts are 42, 26 and zero.

## Nineteen through twenty-two digits

There must be nine cross lengths by REPEATED-DIGIT-NINTH.md. Of all support-orbit placements, exactly 8, 40, 298 and 1,344 respectively reach total quota nine. In every one, the four individual quotas sort to 2,2,2,3. The actual numbers of true cross lengths must therefore match all four quotas.

Choose any representatives and an edge in the unique three-hue bank. Such an edge exists among the representatives because every norm occurs at these sizes. Translate its endpoints and divide by their complex difference to normalize them to 0 and 1. This is a Euclidean similarity by a unit of the integral chart, carries its residue norm bank to bank 1 by multiplication by the reciprocal edge norm, and permutes all other banks. Consequently the entire physical palette fits (3,2,2,2) in this normalized order. This also explains the coarser normalization when using just the bound eleven: since each bank on twenty or more digits has at least two hues and at most three, a total at most eleven guarantees a two-hue bank which can instead be normalized to bank 1 and padded to (2,3,3,3).

The representative normalization, ring chart and first nonzero tangent chart are those of SEVENTEEN-DIGIT-LIFTS.md. In the nonzero affine tangent alternative the six possible usable direction masks from twelve permitted slopes are excluded already on nineteen sites. The increment check covers all 255,024 mask/complement pairs. A larger support contains a nineteen-site subset, and the affine norm bounds persist under restriction. The remaining ring and nonaffine tangent charts are exactly enumerated below.

## Twenty-three through twenty-five digits

For s=23,24,25, every bank already contains at least two distinct physical hues on the representatives by SINGLE-NORM-TWENTY.md. Each bank has at most three abundant hues: its maximum cross load is respectively 85, 90, 96 (the three-extra column in no-eight-hue-mate.json). These are strictly below four times s+4. At least one bank has three hues. Pad all banks to three observable slots. The affine tangent obstruction of TWENTY-THREE-DIGITS.md applies because each bank has at least two affine codes and at most three true hues. The directed-increment and translated-pentagon arguments there do not require an equilateral-free hypothesis.

In all sizes s=19 through 25, added sites contribute at most 3·6+3=21 edge witnesses per bank. This is smaller than s+4. Every true abundant length therefore occurs among the representatives. In a bank with observed representative-code frequencies f_1,...,f_b and m true hues, distribute the m true hues into nonempty groups of sizes g_i over the observed codes. At least the sum of max(0,(s+4)g_i−f_i) further witnesses is needed. Minimize over all such distributions. Discard the chart if an applicable bank budget cannot be met or no bank can fund its required third hue. This is a necessary test even when multiple true lengths coincide at the observed scale.

## Why the rank test certifies the residual charts

In a bank with three observed codes and a three-hue cap, each code pins a unique physical squared length. The same is true with two codes if the three-hue split exceeds the entire 21-edge budget. Number four representative positions A,D,B,C. If AB and CD share a pinned code, and AC and BD share a pinned code, the vector A+D−B−C is orthogonal to both A−D and B−C, by subtracting the equal squared norms. If their residue diagonals are independent over F5, their physical diagonals cannot be parallel: the ratio of two parallel unit differences is real and reduces to F5. Hence A+D=B+C.

The replay adds the integer row (+1,+1,−1,−1) for every justified relation, indexed by (A,D,B,C), and reduces rows over F101. Whenever it records rank at least s−2, a minor is nonzero mod 101 and therefore also nonzero over the rationals. The vectors of ones, real x coordinates and real y coordinates all belong to the real kernel. Its dimension is at most two, so all s physical points are collinear. An endpoint of a collinear s-set realizes s−1 distinct distances, more than the allowed twelve. Row generation and pivot selection are deterministic; high-three-mates.mjs computes the rank bound directly for each chart.

| s | Ring visits | Nonaffine tangent visits | Ring passes coarse test | Tangent passes coarse test | Tangent charts excluded by rank | Survivors |
|---:|---:|---:|---:|---:|---:|---:|
|19|8,236|0|0|0|0|0|
|20|778|0|0|0|0|0|
|21|36|0|0|0|0|0|
|22|0|0|0|0|0|0|
|23|16,007,057|534,336|0|50,600|50,600|0|
|24|1,632,816|50,968|0|4,600|4,600|0|
|25|79,500|2,360|0|200|200|0|

A visit counts a clique in each padded palette containing it. Every permitted clique is visited at least once; multiplicity does not affect the exclusion.

## Replay

In this directory compile with `c++ -O2 -std=c++20 three-extra-capacities.cpp -o capacities` and run `./capacities s` for each integer s=8,...,25. Run `node three-extra-middle-affine.mjs`. For each s=19,...,25 run `node high-three-mates.mjs s ring` and `node high-three-mates.mjs s tangent`, substituting the decimal digit count. The corresponding machine output, dependency hashes and exact replay commands are in three-extra-receipt.json. The earlier results used in this proof have their independent replays in the linked-by-name companion files.

This is an ordinary mathematical proof with exact finite computation in the stated arithmetic class. The complete field theorem still awaits a native Lean proof.
