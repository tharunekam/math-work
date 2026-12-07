# Exact principal congruence collisions through marked length 50

Use the standard generators of the integral modular group and reduce modulo n≥1341. Exactly 43 such moduli have a nontrivial principal projective word of length at most 50. At each one the shortest length is exactly 50. The same minimum applies to the signed principal kernel. The exceptional moduli are

1342, 1346, 1350, 1352, 1356, 1360, 1362, 1364, 1366, 1370, 1372, 1374, 1376, 1378, 1380, 1382, 1386, 1388, 1394, 1402, 1420, 1434, 1436, 1440, 1458, 1460, 1486, 1488, 1506, 1508, 1514, 1518, 1520, 1524, 1526, 1532, 1538, 1550, 1562, 1614, 1638, 1640, 1658.

The same calculation gives a separate result for the actual last sphere. At every modulus n≥1341 its positive-exponent and negative-exponent split clusters, when present, have mutual projective right distance at least 46. A split has a signed pure lift of exact length k and its opposite lift at the signed diameter D, with k=D−1 or D−2 and 25≤k≤93n/200. This use of the signed terminal conditions is essential: many translations have a genuinely short nonparabolic spelling at these moduli.

## Complete enumeration independent of a modulus ceiling

Enumerate the projective integral matrix ball through radius 25 by its three distinct right moves S,T,T⁻¹, with a canonical integral sign. It contains 1,028,452 matrices. Group them by their bottom row up to sign, recording for every such row all possible top rows and the minimal integral marked length. The 242,786 distinct bottom rows have coordinate height at most 1549. A word of length ≤50 factors as AB⁻¹ with both halves in this ball. If two rows are integrally equal up to sign, AB⁻¹ is an integral translation. A nontrivial translation in the principal kernel has length at least n, by its reduced syllable length in C₂*C₃. Otherwise a modular row coincidence requires a nonzero signed row difference n(i,j). Thus n≤3098 and both |i| and |j| are at most floor(3098/1341)=2.

Avoid scanning every pair of the million matrices. For each possible primitive direction (i,j), enumerate parallel differences by indexing a row (x,y) at i y−j x. Handle both overall modular signs. The absolute content of a difference is a multiple of the modulus; test every divisor at least 1341. For each of the resulting 5,570,924 signed row matches with multiplicity, compare the stored top rows at the same modular sign. This makes 16,813,628 matrix comparisons. Congruent top rows give the actual length and explicit two integral halfword endpoints in the ledger. The search is exhaustive for every n≥1341. A signed kernel word projects to a projective kernel word. Conversely every exceptional integral word here contains a rotation, whose sign can be switched without changing the length or the integral projective element. Thus both metrics have the asserted first kernel length.

The earlier sharp-injectivity dichotomy already controls the radius floor(log_α n), including Pell trace exceptions. This census resolves all moduli together through the specified length, including those where radius 25 lies beyond that general guarantee.

## The original signed sphere at radius 25

At all 43 exceptional moduli every colliding integral endpoint has projective distance exactly 25 and is a nontranslation. Therefore its two signs both occur at signed distance 25, by changing one rotation sign. No endpoint collides with an earlier projective layer. The first signed sphere loses precisely twice the projective multiplicity loss, including the case of more than two points in one fiber. At n=1440 there are 106 two-element fibers and two three-element fibers, yielding projective loss 110 and signed loss 220. At every other exceptional n all nonsingleton first fibers have two elements.

The integral projective sphere at 25 has 392,836 points. The signed sphere has 785,672: each nontranslation has both signs at its projective distance, and the two missing opposite lifts on the two pure-translation rays are replaced by the delayed lifts from radius 23. In the integral group a pure transport T^j has its unique length-|j| projective spelling (its 2|j| reduced free-product syllables force all letters to be translations in a shortest spelling). The other signed lift has length |j|+2, by parity and by appending S². Thus the actual signed rank counts, for **all** n≥1341, are as follows.

| Projective loss at 25 | Original signed g_25 | Moduli |
|---:|---:|---|
| 0 | 785,672 | Every n≥1341 outside the 43 listed exceptions |
| 25 | 785,622 | 1394, 1402, 1434, 1458, 1486, 1506, 1514, 1532, 1550, 1562, 1614, 1640 |
| 31 | 785,610 | 1362, 1378 |
| 50 | 785,572 | 1342, 1346, 1350, 1356, 1360, 1376, 1420, 1436, 1460, 1488, 1508, 1524, 1526, 1638, 1658 |
| 55 | 785,562 | 1364 |
| 62 | 785,548 | 1352, 1370, 1372, 1382 |
| 75 | 785,522 | 1366, 1386 |
| 100 | 785,472 | 1518, 1520, 1538 |
| 110 | 785,452 | 1440 |
| 112 | 785,448 | 1388 |
| 124 | 785,424 | 1374, 1380 |

## Longer translation separation at actual split points

The same bottom-row comparison applies when AB⁻¹ is only required to be a translation modulo n. After matching the rows projectively, its exponent is the signed top-right entry of the quotient. Keep products with total halfword length ≤45 and cyclic absolute exponent greater than 45. There are 44 possible levels. An integral translation cannot yield such a path. Conversely every nonintegral path in this range occurs in the enumeration. Two opposite split exponents would differ by 2k or 2k±1 up to sign. Comparing the complete list with the permitted k range leaves 184 (n,k) candidates.

In 180 cases the ledger supplies a strictly shorter projective spelling of T^k, ruling out the pure-shorter-lift condition. To obtain a certificate choose c=nz and a=1+nx with a invertible modulo nz. The congruence

    (1+nx)y ≡ zk−x (mod nz)

gives d=1+ny and b=(x+y+nxy)/z, so the determinant-one matrix with rows (a,b),(c,d) reduces to T^k. Nearest-integer Euclidean elimination produces a sequence of translation exponents separated by rotations and a final pure translation. The verifier checks the whole multiplication modulo n and the strict length bound for each stored word. A shorter projective route at that cyclic exponent must use a rotation, hence reaches either signed lift at that length.

The remaining four candidates are k=32,33 at n=1379 and k=35,36 at n=1447. In all four, the size of the group exceeds the entire possible signed ball at k+2. For transparency, an integral S-edge with near endpoint at distance r has its other endpoint at r+1. In each outward hexagon the other two S-edges have nearer endpoints at r+1 and r+2, by the two paths along that hexagon; all descendants attach along these separating edges. For the initial S-edge both adjacent faces are outward. Consequently the number of S-edges with minimum distance j≥1 is 2F_(j+1), and the projective ball through r≥1 has exactly 2F_(r+4)−6 vertices. A signed ball has at most twice as many. At the four listed k the elementary upper bounds 4F_(k+6) are respectively 156,352,676; 252,983,944; 662,320,564; and 1,071,657,184. The finite signed groups have orders 2,568,779,136 and 3,029,740,176 respectively. Hence their diameters exceed k+2. This rules out all four terminal splits and proves the separation.

Run `node verify-principal-and-cusp-through-50.cjs` for the full census and constructive word certificates. Counts of congruence tests include both modular signs and the enumerated orientations.
