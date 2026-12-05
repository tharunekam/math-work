# Face counts for the nonorientable double mapping cylinder

The order complex of the comparison maps from (M(6) × ℝP²) to (M(2) × ℝP²) and (M(3)) has face vector

`(6465, 176888, 1017498, 2219754, 2070720, 698040)`.

The signed top boundary therefore has 698,040 columns, 2,070,720 rows, and 4,188,240 nonzero entries before removing unused rows. Each top simplex has six distinct facets. The ordinary Euler characteristic is 1. The exact count supplies dimensions for the integral test; a rank or determinant certificate is still required.

| Location of a flag | Vertices | Edges | Triangles | 3-simplices | 4-simplices | 5-simplices |
|---|---:|---:|---:|---:|---:|---:|
| Central poset | 4,681 | 70,944 | 239,064 | 289,440 | 116,640 | 0 |
| Left poset | 1,705 | 24,552 | 81,168 | 97,200 | 38,880 | 0 |
| Right poset | 79 | 240 | 162 | 0 | 0 | 0 |
| From center to left | 0 | 64,009 | 532,680 | 1,374,432 | 1,416,960 | 511,200 |
| From center to right | 0 | 17,143 | 164,424 | 458,682 | 498,240 | 186,840 |

## Count by endpoints

The face numbers of the Moore complex M(d), grouped by cardinality one through three, are (3d+4,12d+3,9d). The projective plane has face numbers (6,15,10). Each order-complex face is a flag. A flag lies wholly in one poset or passes once from the central poset to exactly one endpoint.

Write (D(a,b)) for the flag polynomial ending at a specified pair of simplices of cardinalities a and b, with the variable z marking the number of flag elements. The one-element flag contributes z. Every longer flag has a unique penultimate pair of nonempty subfaces of sizes i,j. Thus (D(a,b)) is z times the quantity one plus the sum of the lower polynomials over all proper subpairs, with multiplicity binom(a,i) binom(b,j). Taking b=1 gives the polynomial for an ordinary face. For a Boolean interval of rank h, the analogous polynomial ending at its top is (E(h)=z(1+∑_{k<h} \binom{h}{k} E(k))), with (E(0)=z).

In a crossing flag let c be the last central face and y the last endpoint face. The initial central flag has polynomial D. The endpoint flag after c is a nonempty flag in the Boolean interval from the image of c up to y, ending at y. Its polynomial is E. For a left endpoint the interval rank is the sum of the differences of simplex cardinalities in the two factors. For a right endpoint only the Moore-factor difference enters, since the comparison map forgets the projective plane. This counts comparable pairs even when distinct consecutive central elements have identical images.

Under the quotient (M(6)→M(e)), with q=6/e, a target simplex has q preimages except for the three base vertices, the cone tip and the three base edges, which each have one. For each pair of cardinalities i≤k, start with q times the ordinary incidence count and subtract q−1 times the incidence count for those exceptions. For an exceptional vertex and k=1,2,3 these latter counts are 4, 6+9e and 12e. For an exceptional edge and k=2,3 they are 3 and 3e. An exceptional triangle never occurs. This determines all mixed-flag multiplicities from ordinary binomial coefficients and the two factor face vectors.

## Reproduction

Run `python3 research/lefttosolve/mo-364725/nonorientable-cylinder/flag_counts.py` at commit `ae00f96c10537b7023e765f53a2d2700f158d7c9`. The program uses only Python's standard library, enumerates neither flags nor boundary entries and verifies the dimension and Euler characteristic. These counts concern the candidate defined in `c12d562f94e8f86c80f3423ab3048e058038e221:research/lefttosolve/mo-364725/crt-mapping-cylinder/NEXT-NONORIENTABLE.md`.
