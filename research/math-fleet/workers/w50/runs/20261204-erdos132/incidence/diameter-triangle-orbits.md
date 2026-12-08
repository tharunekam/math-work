# A diameter triangle forces at most one external point per lower doubling orbit

Independent continuation of lower-exceptional-palette.md (6a47fbe89f8bd92542dce51d4c90cfadadf5c72a). Foreground lease generation 3 is protected. Ordinary mathematical proof, Lean candidate and arithmetic replay, not a canonical submission.

**Theorem.** Let a real planar set contain an equilateral triangle of physical diameter sqrt(D). Every other realized squared distance belongs to a finite collection of doubling orbits (ratio in 4^Z), all at one lower valuation grade at a place above 3. Assume each external point has its three squared distances to the triangle's vertices in a single lower orbit. The only higher distance is D itself. Then there is at most one external point per orbit. In particular with two lower orbits n<=5.

**Geometry.** Divide lengths by the diameter. The triangle vertices in chart (x,y) with physical norm Q=x²+3y² are (0,0),(1,0),(1/2,1/2). For any point with squared radii a,b,c to these anchors, expansion gives

3(a²+b²+c²)-(a+b+c)² = 2(a+b+c-1).

For two points p,q let δa,δb,δc be differences of their squared radii. Expansion gives

3(δa²+δb²+δc²)-(δa+δb+δc)² = 6 Q(p-q).

The three squared radii uniquely determine the point: a-b=2x-1 and a-c=x+3y-1.

Every external point has all three radii strictly below one. Its largest physical radius L is strictly greater than 1/2: if all radii were at most 1/2, the triangle inequality on every anchor pair would be equality, forcing the point to be the midpoint of each pair, impossible. Since two distinct physical radii in one orbit differ by a factor at least two, (1/2,1) contains at most one orbit member. Thus L is common to every point of that orbit. If two radii are smaller than L both are at most L/2, so their sum is less than one, impossible. The squared radius pattern is (R,R,S) up to permutation with 0<S<=R<1 and R=L².

The trace becomes (R-S)²=2R+S-1. At fixed R the difference of the trace polynomial for S,T is (S-T)(S+T-2R-1). Its second factor is strictly negative for S,T<=R. Thus S is unique, including the all-equal case. Distinct external points in the same orbit must have different permutations of exactly this triple. Their squared radius differences are (R-S,S-R,0) up to permutation. The difference trace gives normalized squared separation W=(R-S)² strictly below one. If R=S, identical triples identify the points.

**Valuation contradiction.** Return to physical units: the trace yields W_phys=2R_phys+S_phys-D, since W_phys/D=(R_phys/D-S_phys/D)^2. Divide by the lower-orbit unit R_phys: W_phys/R_phys=2+S_phys/R_phys-D/R_phys. The middle ratio is a power of 4, hence an integral unit of residue 1 in characteristic three; the last has residue zero. The sum reduces to 2+1=0. Thus W_phys has strictly higher valuation than the lower grade. The only higher physical squared distance is D, contradicting W_phys<D.

**Application.** In the rank-two anisotropic F3 Gram quotient of the three-orbit two-grade opposite lower palette, a fiber of size three when the only higher distance is the diameter is an equilateral diameter triangle. Every external point has the same residue distance to all three fiber vertices, and hence its three distances are in the same lower doubling orbit (the two lower orbits have distinct residues 1,-1). This improves the previous n<=11 triangle-fiber bound to n<=5. The verified 5..10 theorem covers it. Only a diameter matching with fibers of size at most two (n<=18) remains in this particular anisotropic opposite-lower profile.

The ordinary proof works for any number of lower orbits with the per-point condition. The full valued-field and geometric transfer is not kernel-checked. Twelve candidate Lean lemmas give exact chart, trace, gap, uniqueness, residue map and finite injection. Exact replay corroborates the polynomial identities, not the universal Lean proof.
