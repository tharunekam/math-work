# Excluding all elliptic-cone short caps

In a seven-dimensional ternary translation model, the 112 short projective points cannot all vanish on a rank-six quadratic form. This excludes an entire family of regular completions independently of the original 36 signed lines or any chosen rooted specimen. The previous cap theorem leaves only a rank-seven parabolic quadric if a nonzero quadratic vanishes on all shorts. A short cap with no vanishing quadratic remains possible under this test.

## Projecting the cone

A rank-six form which could contain 112 cap points is elliptic on the six-dimensional quotient by its radical. Normalize the quotient to the diagonal form with six unit entries over the ternary field, and write v for the projective vertex. The equality case in the 280-plane count gives v outside the short cap S. Each of the 280 singular lines of the 112-point quotient elliptic quadric lifts to a projective plane containing exactly four short points. [Incidence proof](QUADRICS-THROUGH-112-CAPS.md)

On each of those lifted planes the four points are a quadrangle. The three affine lifts over a projective quotient point thus contain 0, 1 or 2 members of S. Denote the corresponding values by 0, 1 and 2. On every base line the four occupancies are either 2,2,0,0 or 2,1,1,0. Indeed they total four. The only other pattern would be 1,1,1,1, leaving the external vertex on no secant of the quadrangle; every external point in a ternary projective plane is on one or two secants of a quadrangle.

If no fibre is single, all 112 cap points form 56 double fibres. The unique-host argument giving at most 50 secants through a nonshort point excludes that case, allowing arbitrary choices of the omitted lift. [Projection proof](SHORT-CAP-PROJECTION.md)

## Exhaustive quotient classification

On each base line the number of singleton fibres is 0 or 2. The singleton indicator belongs to the binary nullspace of the 280 by 112 line incidence matrix. Reduced echelon elimination gives rank 91. Exhausting its 2,097,152 codewords and rejecting each nonzero one containing a whole line finds 1,134 hyperovals of size 32, 4,536 of size 40 and 648 of size 56. For an independent literature check on the size spectrum, see Pasechnik, *The extensions of the generalized quadrangle of order (3,9)*. [DOI](https://doi.org/10.1006/eujc.1996.0066)

Fix a singleton mask. On any line with two singletons the other two points must have opposite meanings, empty and double. Join each such pair by an edge. A bipartite colouring fixes the meanings up to one swap per connected component. Exhaust those swaps and require each remaining base line to have precisely two double and two empty points. All 648 size-56 masks fail bipartiteness. All 4,536 size-40 masks are bipartite and have zero final assignments. Each of the 1,134 size-32 masks has exactly twelve final assignments. Thus there are 13,608, each with 32 singleton and 40 double fibres. The source generates every case from ternary coordinates; these figures use no classification result as an input.

An orbit from the first admissible assignment contains all 13,608. The generators on the quotient are adjacent coordinate transpositions, sign change of the first coordinate, reflection in (1,1,1,1,0,0), and the block map (x,y) to (x+y,x−y) on three disjoint pairs of coordinates. The last map multiplies the form by −1; the other generators preserve it. All are projective similitudes and transport an admissible assignment to another one. Equality of the orbit size and the full enumerated assignment count proves transitivity.

## Heights and the actual projective cap

Fix the quotient assignment. For each singleton store its chosen ternary height on a fixed normalized quotient vector. For each double fibre, store the height of its omitted lift instead. On a 2,1,1,0 line let u=a p+b q be the normalized double base point in terms of the two normalized single base points. Here a and b are nonzero. The projective line joining the two chosen single lifts intersects the double fibre at height a h(p)+b h(q). Avoiding a cap triple requires this height to be exactly h(u), the omitted height. The 160 base lines of this type give a linear system on 72 variable heights and omissions. Its ternary rank is 66, hence its nullspace has dimension six. All restrictions of linear forms on the quotient solve it. These restrictions have dimension six because the 72 occupied quotient vectors span the six-dimensional space. This last rank is checked separately on the explicit vector coordinates. Therefore every possible height function is removed by a linear shear of the vertex coordinate. The single normalized candidate has height zero on the 32 singleton points and the two nonzero heights on each of 40 double fibres.

Any cap triple involving distinct quotient points would project to three collinear singular points. The entire quotient line would be singular since the restriction of a quadratic to a projective line having three zeros is identically zero. Thus the lifted-line tests cover all such triples. The final fixed-coordinate test also directly verifies the 112 points form a cap.

## A separating weight rules out the candidate

For each point outside the cap let d be the number of projective secants of the cap through it. Define the integer weight by the following table, taking zero weight on each of the 112 cap points.

| Nonshort secant count d | Weight | Number of points in the indicated classes |
|---|---:|---:|
| 5, 6, 10, 11, 13, 14 | −2 | 592 |
| 12, 15 | 1 | 312 |
| 16, 20, 40 | 7 | 71 |
| 36 | 13 | 6 |

The sum on all 981 nonshort points is −297. Enumerating every one of the 925,771 projective planes in reduced echelon form gives 26,380 containing exactly four of the short points. Each has nonnegative weight. A separate program formed the spans of all triples from the cap and independently generated the same number of planes and the same complete weight histogram. In the regular model each nonshort point has a unique vector host, so the sum of the weights of its 109 vector hosts must be the total weight −297. This contradicts nonnegativity for every possible host.

The standalone program includes the occupancy classification, projective group orbit, phase rank, literal cap construction and all 925,771 host checks. Its output records all 112 projective labels and the exact histogram. The linear optimization used to find the weight does not enter the verification. Run `node classify-and-exclude-elliptic-cone.mjs` in this directory.

Executable file commit 4323e3d17c9907b13bf1d1afebc9e4a698ead8bc. Literal coordinates and output commit 2938d643c555505911568479f9ac315e4e1877b1. Projection bound commit 9935977c6a0b83a2a38c02c63ce1c2726251997c.
