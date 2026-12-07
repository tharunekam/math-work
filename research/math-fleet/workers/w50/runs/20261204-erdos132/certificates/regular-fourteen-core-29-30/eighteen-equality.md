# Equality outside the regular 28-gon

Suppose a planar set A has 18 sites, contains a regular 14-gon of unit circumradius centered at the origin, determines at most 14 distances, and has a site outside its regular 28-gon. There are precisely three possibilities up to ordinary Euclidean congruence. Each consists of the original polygon, its center and the following three additional sites on vertex rays. The rays are indexed cyclically by 0,…,13 and T=2 cos(π/7).

| Secondary radius | Secondary ray indices |
| --- | --- |
| 2+T−T² | 0,4,9 |
| T²−1 | 0,1,2 |
| T−1 | 0,3,6 |

All three have 14 positive distances. Their common unordered frequency profile is 3,6,6,6,6,7,9,14,14,14,15,16,17,20, so exactly 13 distances are rare at 18 points.

## Reduction to two quadratic roots

Use the single-orbit and four-secondary-site exclusions in Regular14SingleOrbit.lean and Regular14ObservedLine.lean, together with the center exclusion in Regular14Nineteen.lean. Off the regular 28-gon, equality at 18 forces a center and precisely three nonunit secondary sites of a single common radius |b| and common angular phase v∈{0,1}. Rotation and reflection of the original grid act on their indices dihedrally. Changing the sign of b rotates all three secondary indices by seven. There are 16 dihedral orbits of three indices. The equality-case proof below uses these geometric inputs. Its finite lifts are independently replayed, and the separately supplied transparent Lean file checks the residue rows.

Set w=exp(2πi/28), t=w+w⁻¹, and q_j=w^j+w^(−j). The seven old squared chords are O={2−q_(2i):1≤i≤7}. The center supplies the additional squared distance 1∉O; a unit chord of an even grid would require a sixth root of unity of order 6, which is absent at order 14. An angular bank is the collection of squared lengths
1+b²−b q_(2j+v), with 0≤j<8−v. Those values are distinct. If no member of that bank equals an old chord, the vertex phase (8 entries) would already give 15 labels. In the edge phase, all seven nonold labels are then angular, so one equals 1. Thus b solves
b²−q_(2j+v)b+(1−r)=0 for some r∈O∪{1}. This leaves exactly 120 monic quadratics including repetitions. Their roots and the three secondary offsets give every remaining possibility; the other available squared labels are 1, b² and b²(2−q_(2d)) for each cyclic index difference d.

## Exact finite exclusions and lifting

Map w to a primitive 28th root in F_p for any one of the recorded split primes p. The cyclotomic specialization is well-defined by the primitive root order. Because b satisfies a monic quadratic over the integer cyclotomic order, a homomorphism from that order extends to the order with b adjoined into an algebraic closure of F_p by lying over; the resulting image bₚ belongs to F_(p²). Every equality of squared lengths in characteristic zero survives specialization. Consequently more than 14 residue labels rules out the physical root. Every square root of a base-field discriminant is enumerated by the two coefficients in F_p[s]/(s²−u) for a checked quadratic nonresidue u.

Exactly 239 roots occur across the 120 split quadratics (with repetitions across quadratics). Twenty-nine are 0 or ±1. For each of those we check the associated integer quadratic identically vanishes at that very candidate and check that the other root is distinct after specialization, or is the same algebraic number already in characteristic zero. Thus these 29 cannot come from a nonzero, nonunit physical radius. For the remaining 210 roots there are 3,360 root-and-triple checks. Twelve survive, comprising four repeated input representations per class in the table above. They all have v=0 and have the signed residue of the displayed radius. For every surviving quadratic the characteristic-zero substitution of that signed candidate vanishes. If its second root is indistinguishable modulo p, the source additionally checks twice the proposed root equals the trace coefficient identically. This proves there is exactly one possible lift in every retained root fiber.

The characteristic-zero substitution uses six integral coefficients in t with t⁶−7t⁴+14t²−7=0, from the cyclotomic relation of w. Direct model cardinality and frequencies use the cubic T³−T²−2T+1=0. The cubic is irreducible by the rational-root test. Its unique real root greater than 9/5 is 2cos(π/7). Reduction in the cubic coefficient basis therefore verifies equality and inequality of actual squared lengths. The three models are incongruent: their full 14-site circumcircle is unique, since a different circle meets it in at most two sites and there are only four remaining sites. The distinct positive radii relative to that circumcircle then separate the models.

| Prime | Primitive root | Quadratic nonresidue | Root–triple tests | Surviving classes |
| --- | --- | --- | --- | --- |
| 1009 | 139 | 11 | 3360 | 3 |
| 2017 | 62 | 5 | 3360 | 3 |
| 2801 | 126 | 3 | 3360 | 3 |

The replay is `node classify-eighteen.mjs`; verbatim outputs are in `classify-eighteen.json`. The transparent first-prime Lean input is `Regular14EqualityCounts.lean`. Its assertions cover the residue arithmetic and all 16 angular index orbits. The characteristic-zero arbitrary-real classification in this note additionally uses the lifting argument above. The physical endpoints for the two upper bounds and an eighteen-point sharp example have their own stock Lean sources and receipts.
