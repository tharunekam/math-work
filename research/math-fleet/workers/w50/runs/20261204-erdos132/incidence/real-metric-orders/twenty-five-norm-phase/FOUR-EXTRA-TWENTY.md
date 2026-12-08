# Four extra sites on at most twenty occupied digits

Let S contain n≥5 distinct Euclidean sites whose coordinate field has a conjugation-stable place over five inducing Frobenius on residue field F25. In a normalized integral chart with a unit difference, let s count the occupied residue digits. If n=s+4 and s≤20, at least two positive distances occur between one and n times on unordered pairs.

The unrestricted result for n≤10 permits s≥7 below. Suppose the diameter D is the sole rare length. The total number of same-digit pairs is at most binom(5,2)=10, and each such squared length has positive valuation. Every cross-digit squared length is a unit. Consequently all same-digit distances equal D. No four planar sites are equidistant. Three sites in one digit would form a diameter triangle with a disjoint diameter edge in another digit, excluded by Erdos132.TransitiveDiameter.meets_triangle. Thus exactly four distinct occupied digits are doubled. Write U for the s occupied digits and T for the four doubled digits. Every true cross length occurs at least n+1=s+5 times.

## Individual bank quotas

Write Q(x,y)=x²+2y² on F5². For each h≠0 let e_h be the number of unordered representative edges of norm h and deg_h(a) the corresponding degree at digit a. The actual number E_h of cross edges in bank h is

E_h = e_h + Σ_(a∈T) deg_h(a) + #{{a,b}⊂T : Q(a−b)=h}.

Thus bank h contains at most L_h=floor(E_h/(s+5)) abundant lengths. Every occupied bank must have positive quota. For s≥8 every bank is occupied since each nonzero norm graph has independence number seven. The repeated-digit classifications in TWO-EXTRA-SITES.md and REPEATED-DIGIT-NINTH.md supply lower bounds for the total number of cross lengths. The checker uses lower bounds 4 for s=8, 5 for s=9,10, 6 for s=11,12, 7 for s=13,14, 8 for s=15 and 9 for s≥16. At s=7 it imposes only the occupied-bank condition.

A quota-one bank cannot contain an edge between two doubled digits: four equal cross lengths would give coincident segment midpoints, whose residues are distinct because 2 is a unit. For each doubled digit every neighbor in any quota-one bank is situated on the physical perpendicular bisector of its segment. The normalized displacement from that segment's midpoint therefore lies along one common residue direction for all of those neighbors. This excludes all eligible placements through s=14.

## The common first variation

Write u_a for the half-difference in doubled digit a and choose a real element λ of their common positive valuation. Let v_a be the nonzero residue of u_a/λ. These vectors have the same nonzero norm because all the segments have the same actual length. Multiplying λ by a real unit changes their norms by a square in F5. We may take the common norm to be 1 or 2. Each of those fibers has precisely three possible unoriented vectors up to sign, and swapping a segment's endpoints absorbs its sign.

At an occupied neighbor b the difference of the squared distances from any chosen site at b to the two endpoints at a has first variation 4〈b−a,v_a〉, with 〈(x,y),(X,Y)〉=xX+2yY; only its sign and a uniform factor depend on conventions. For a quota-one bank this projection must vanish. If an entire quota-two bank contains a doubled–doubled edge, the proof in MATCHED-NORM-THREE.md shows that every such projection at every marked site vanishes. In the remaining quota-two banks, all nonzero projections have the same magnitude up to sign in F5: the difference of the two available true squared lengths is fixed, so whenever a projection is nonzero it equals this difference at the common grade up to sign and the same uniform scaling. Thus in that bank one may see at most one of the two nonzero sign classes {1,4} and {2,3}.

Finally, for each a,b in T and d=b−a, put p=〈d,v_a〉 and q=〈d,v_b〉. The four squared cross lengths between these doubled segments have, at the common grade, a translate and uniform nonzero multiple of {0,p,q,p+q}. The cardinality of this residue set is at most L_{Q(d)}. Independent sign choices for p and q merely translate the set, so the test on unoriented vectors is valid.

## Exhaustive enumeration

The program checks every s-subset of F25 up to translation, multiplication by a nonzero field element, and Frobenius conjugation. These transformations permute norm banks, preserve the projection obstructions after common scaling, and send placements of four marked sites bijectively to the transformed placements. Every four-subset of each chosen support orbit is tested. The last column counts placements admitting a common norm fiber and four directions satisfying all the tests above.

| s | Placements | Passing bank quotas | Passing bisectors | Passing all projections |
|---:|---:|---:|---:|---:|
| 7 | 15,155 | 244 | 0 | 0 |
| 8 | 66,920 | 13,449 | 0 | 0 |
| 9 | 223,776 | 3,868 | 0 | 0 |
| 10 | 591,570 | 76,739 | 0 | 0 |
| 11 | 1,259,940 | 541 | 0 | 0 |
| 12 | 2,204,730 | 34,509 | 0 | 0 |
| 13 | 3,184,610 | 4 | 0 | 0 |
| 14 | 3,821,818 | 299,914 | 0 | 0 |
| 15 | 3,845,205 | 454,415 | 454,415 | 0 |
| 16 | 3,232,320 | 0 | 0 | 0 |
| 17 | 2,275,280 | 65 | 65 | 0 |
| 18 | 1,324,980 | 2,779 | 2,779 | 0 |
| 19 | 655,044 | 7,499 | 7,499 | 0 |
| 20 | 266,475 | 16,805 | 16,805 | 0 |

Compile with `c++ -O2 -std=c++20 four-extra-projections.cpp -o four-extra` and run `./four-extra s` for each decimal s from 7 through 25. The option `--placements` also emits each surviving marked support with its four quotas. The complete counts and source provenance are in four-extra-projections.json. Above twenty digits the respective remaining placement counts are 3, 751, 8,717, 10,626 and 12,650. Additional chart tests are required there. The finite exclusion here has not been assembled into a Lean theorem.
