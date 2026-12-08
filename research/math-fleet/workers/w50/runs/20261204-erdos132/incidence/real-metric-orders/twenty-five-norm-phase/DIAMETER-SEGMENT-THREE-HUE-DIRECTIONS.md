# Three-hue banks between matched diameter segments

Mark one segment of global diameter D in each of several distinct stable F25 digits. Their complex half-vectors have common norm and common valuation. Up to a common residue scale, their unordered initial vectors have three possible values. The following grade strengthens the two-hue constraints in CONGRUENT-SEGMENT-CROSS-BANKS.md.

Let u,v be two such half-vectors and w the difference of their midpoints, a first-scale unit. Put a,b equal to the leading scalar projections on the residue displacement d of w. Any bank with at most three physical hues must have at most three distinct leading tags ±a±b in F5. When the initial directions of u,v coincide, orient their vectors so that their reductions agree. If a=0, their common initial line is perpendicular to d. If a≠0, the middle two cross edges have the same tag and the other two have different tags distinct from it; their two true squared distances must be equal. Thus w is perpendicular to u−v. Since |u|=|v|, u−v is perpendicular to u+v. The two actual vectors cannot be equal: parallel diameter segments in distinct digits would make a cross length exceed D by averaging |2u+e|² and |2u−e|² for the nonzero midpoint difference e. So w is parallel to u+v. Its initial direction is the common line of u and v, as 2 is a unit. In sum, when a three-hue bank connects equal initial states, d is parallel or perpendicular to that state. The no-parallel condition is specific to diameter segments.

The code `diameter-segment-three-hue-directions.mjs` enumerates every actual norm-bank capacity vector with entries 2,3,4 (four means unconstrained); an occupied bank cannot have just one actual hue. For each support orbit of size at least eight all four norms occur. Run with argument 25. For each possible squareclass of the common segment norm, enumerate the three available unoriented initial vectors at each marked digit. Reject a two-hue edge unless both projections vanish, and a three-hue edge unless it passes the leading-tag and the same-state necessary conditions above. The constraint solver uses binary-domain tables and exhaustive branching on the remaining finitely many choices. A capacity vector is counted as surviving if any direction assignment is feasible, regardless of further geometric obstructions.

| Marks | Number of support orbits | Lowest total capacity | Number of orbits at that minimum |
|---:|---:|---:|---:|
|8|956|12|31|
|9|1776|12|13|
|10|2817|12|5|
|11|3818|12|1|
|12|4454|12|1|
|13|4454|14|3664|
|14|3818|14|971|
|15|2817|14|61|
|16|1776|15|1776|

For every size from sixteen to twenty-five the minimum is fifteen. Thus eight marked diameter digits require at least twelve true cross hues, thirteen require at least fourteen, and sixteen require at least fifteen, with no assumptions on the other points in those digits.
