# Every eleven-point orbit is an arc and meets each plane in at most four points

Assume each noncollinear triple of a Steiner triple system on 133 points generates a plane of order 13. An automorphism of order 11 fixes one point and permutes the remaining points in twelve cycles of length 11. For each such cycle A, no three points of A are collinear and every plane meets A in at most four points. In particular the 165 triples in A require at least six distinct orbits of planes. If u and v are the numbers of plane orbits meeting A in four and three points, respectively, then 4u+v=15 and u is at most three.

W102 proved the same order-11 cap and four-point intersection bound via outside-orbit patterns and exact cover of the remaining plane pairs. The independent calculation here instead marks the five coordinates on both classified Steiner tables and follows the forced phase differences. [W102 proof](https://github.com/tharunekam/math-work/blob/3b0c631db84b90a37c9b84a579b07e4b36a7320c/research/lefttosolve/mo-460505/w102/symmetry/PRIME_ORBITS.md)

## The internal lines and the five-point candidate

Identify A with the additive group of the field of order 11. If an internal physical line exists, its six directed differences are distinct by uniqueness of the line on a pair. All 110 triples with this property are affine images of {0,1,3}. Developing this one line under translations, closure of {0,1,2} already contains all eleven points. This triple must then generate a 13-plane containing A. A plane and its first translate would share at least eleven points and hence coincide. Such an invariant plane is impossible: it has 13 points while the global permutation has just one fixed point and all its other cycles have length eleven. This proves the arc assertion.

Let D be the intersection of A with a plane P. For any nonzero t, the overlap of P and P+t is empty, a point, or a line. Therefore D and D+t intersect in at most two points, since A is an arc. Counting ordered pairs in D gives |D|(|D|−1) at most 20. Hence |D| is at most five, with equality only for an (11,5,2) difference set. Enumerating the 462 five-subsets gives 22 difference sets, all affine images of D={0,1,2,4,7}.

If |D|=5, each one of the ten plane intersections is a line with two points of A. Its third point is outside A, and is different from the unique fixed point p. Indeed the Steiner involution at p commutes with the eleven-cycle. If it paired two elements in A, it would act on A as a nontrivial involution commuting with its full cycle, impossible in the cyclic centralizer on A. In particular P does not contain p. The other eight points of P are all in free eleven-cycles. If their nonzero per-cycle sizes are n₁,…,nₛ, then their sum is eight and the sum of nᵢ(nᵢ−1) is ten, one for each nonidentity translate. The only partition is 3+2+2+1.

## All local completions of the five points

For an unordered direction d from 1 through 5, D contains two pairs (i,i+d) and (k,k+d). Translation by k−i carries the first pair to the second, so it carries their third points to each other. The five absolute gaps between the pairs, taking the smaller residue in {t,−t}, are 1,2,3,4,5 in order for the displayed D. The five third-point pairs are therefore distinct. They use all available pairs in the four exterior fibers, since those fibers contain exactly five unordered pairs in total. On the eight exterior vertices the resulting graph consists of a triangle, two single edges and one isolated vertex. The directed phase difference along each edge is known. Choosing phase zero at one vertex per component gives coordinates for all thirteen points. Choosing names for the four exterior fibers and choosing their individual origins only relabels the action.

In each of the two Steiner systems of order 13, the verifier assigns the five ordered elements of D to five distinct local coordinates in every possible way. For each candidate it obtains the target graph from local multiplication, solves the prescribed phase differences, and translates the entire proposed plane eleven times. It then uses only the physical products forced by those translates to close triples. The two cases respectively produce 600 and 780 consistent partial tables. Every one contains a triple whose forced closure has at least fourteen distinct points. This contradicts the hypothesis for the proposed plane.

| Markings | First local system | Second local system |
|---|---:|---:|
| Ordered injective placements | 154,440 | 154,440 |
| Placements of a five-point arc | 37,440 | 37,440 |
| Correct degrees on the target graph | 18,720 | 18,720 |
| Consistent phases and physical multiplication | 600 | 780 |
| Forced closure of at least fourteen points | 600 | 780 |

Finally, each of the 165 triples in A is noncollinear and determines a unique plane. Every plane orbit has eleven members. Its intersections with A give 44 triples if the intersection size is four and eleven triples if the size is three. The equality 4u+v=15 follows. Its nonnegative solutions have u+v≥6.

Run `node verify.cjs` and compare the result to [receipt.json](receipt.json). The check uses only finite integer operations and the two explicit local tables. The full source is [verify.cjs](verify.cjs).
