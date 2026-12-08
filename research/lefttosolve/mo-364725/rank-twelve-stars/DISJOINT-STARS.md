# Singleton-column elimination and disjoint signed row stars

Generation 12, run mo364725-resume-20261206t0705z. Input checkpoint d0d960d1a89f5312312cc3dd3e5a018853248aa9. Conditional mathematical result and necessary-condition coefficient census, not an unrestricted proof.

## 1. Primitive puncture

Let A be a signed physical r by (r+1) chart of a full-support rational circuit, with primitive integer relation a and no unit coefficient. Every column has a nonzero entry, necessarily a unit. For any j choose a row z with z_j=±1 and choose integer Bezout coefficients w with sum w_i a_i=1. With u=z_j, set w'_i=w_i-w_j u z_i. Then w'_j=0 and sum w'_i a_i=1 because z·a=0. Thus deleting any single coefficient leaves a primitive vector. This uses the actual unit entry, not coordinate saturation.

## 2. No singleton column in any independent physical row chart

Suppose column j has only one nonzero entry at row s. Delete s and j. The remaining (r-1) by r physical restriction has rank r-1: otherwise the original row rank is less than r, since its other rows have zero at j. The remaining coefficients are its nonzero full-support relation, primitive by section 1. If all physical restrictions of rank <= r-1 have an intrinsic integral column basis, some deletion of this remaining circuit gives such a basis. Indeed the column lattice is the quotient of Z^r by the primitive relation line; quotienting further by all but coefficient k gives Z/(a_k). Index one implies abs(a_k)=1, contrary to the hypothesis. This proves every column has at least two hits in every independent row chart, conditional on the lower-rank theorem. Equivalently the rows with zero at any fixed column span dimension at most r-2: if they had rank r-1, extend their independent selection by a row nonzero at j to get a forbidden singleton. Apply at rank twelve using the computer-assisted arbitrary-ground rank-eleven result 3f828158c5dbfba535b55226f55ab1ff49d3e41d.

## 3. Disjoint row stars and a tight-neighborhood extension

Distinct physical rows share at most one actual column, so for each coordinate j there exist two balanced signed row supports intersecting exactly in j. Moreover, each nonzero coordinate in a row requires another row hitting it; the selected other rows must be distinct because no other row can share two positions with the first. Consequently every row has support size <=r-1. Zero rows cannot occur in an independent chart. These facts do not use the modulus.

More generally take a nonempty proper column set J of size k<r, whose neighborhood consists of exactly k rows. The block U on those rows and J is nonsingular by rational independence. Deleting them yields rank r-k on the remaining r+1-k columns (block triangular rank additivity). Its relation is the restriction of a. Write g for its positive gcd. The lower-rank basis theorem forces at least one remaining coefficient to have magnitude g. Hence g>1. Applying the adjugate to U a_J = -V a_complement gives g | det(U)*a_i for i in J. Since all a_i are jointly primitive, g divides det(U). In particular if every physical k-square minor is 0 or ±1 then no such tight neighborhood exists. With the known small-minor bounds this gives strict Hall expansion for k<=4. This last block argument is mathematical only and is not implemented in the checker.

## 4. Exact necessary-condition census

Regenerate all 20,058,300 coefficient tuples with the preceding window filters; retain the same 88,244 profiles. Negate columns to make coefficients positive. A support mask is sign-balanceable exactly when the sum of its weights is even and a subset has half that sum. Compute all reachable subset sums by bitset recursion from mask minus its lowest set bit (maximum sum 208). Enumerate masks in increasing cardinality through 11. Exclude masks containing the full nonzero coefficient support modulo p for each p in {2,3,5,7,11,13} with p>floor(16/max(a)) and support size >=3: the prior captured-support argument applies since the projected chart index is <=floor(16/max(a)), so the modular kernel has dimension one. For each coefficient class representative, search two remaining masks whose intersection is precisely that position. Class permutations preserve all tested conditions. Early exit only when every representative has a witness; otherwise exhaust all masks. This is a relaxation: the witnesses for distinct coordinates need not be compatible with one another, the signs may not come from the actual boundary, and no physical matrix is constructed.

Six profiles fail, all high-index. The exact excluded tuples and missing coefficient classes appear in CHECK.txt. 1,023 low profiles and 87,215 high profiles survive. The earlier class-balance census excluded none. The new result does not close rank twelve; further work should enforce joint compatibility and the tight-neighborhood condition.

## 5. Lean status

Four candidate declarations formalize the punctured Bezout witness, restricted row equation, support size bound and exact pair intersection. They do not formalize the rank drop, lattice quotient, lower-rank theorem, signed geometry, or census. Native pinned compilation and direct axiom output are required. No unrestricted solution or PR.
