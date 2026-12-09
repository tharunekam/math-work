# Rigid inconsistent prefix: odd ramification, not just unramified

Parent 66393c23605df47232e0336afbc75a289fe80fe8. Same 17-site split F9* palette family; unit reference discriminant and all pairwise norms units. This strengthens the earlier unramified exclusion to every odd positive ramification index e = v(3), under the same split-chart realizability assumptions. No assertion of existence of a suitable place.

**Lemma.** Let a complete DVR of characteristic zero have residue F81, uniformizer pi, v(3)=e. Fix a residue configuration and a normalized metric chart with anchors exactly (0,0),(1,1) and unit reference label 1. Lift the residue generator to a root t of t^4+t-1 by Hensel (irreducible separable mod 3); use polynomial digit representatives in the unramified subring. Consider the edge equations F(X,Y,D)=(X_i-X_j)(Y_i-Y_j)-D_r. Let A be their residue Jacobian together with the five fixed-anchor/reference-label equations. Include only the physically realized labels on this prefix. If A has full column rank and the linear system A h = -(F(representatives)/3 mod pi) with the fixed-coordinate right sides zero is inconsistent, no lift exists for ANY e.

Proof: F evaluated at digit representatives is divisible by 3, hence by pi^e. The true coordinates and labels agree with representatives modulo pi. If the smallest valuation m of any difference is less than e, divide differences by pi^m, reduce modulo pi, and Taylor-expand the quadratic equations. All base terms vanish at this order; quadratic error has valuation at least 2m>m. The resulting nonzero vector lies in ker A, impossible. Therefore all differences have valuation >=e, and hence are divisible by 3 (since 3/pi^e is a unit). Write true variables as representatives plus 3h and divide equations by 3 and reduce modulo pi. This gives the inconsistent linear system. Contradiction. The argument works for every e; odd e is used separately to exclude equilateral triangles via the unit discriminant parity obstruction. All lower-order lifts are thus excluded, not just lifts over an unramified ring. A rigid inconsistent prefix precludes every extension because all its edge constraints must survive restriction.

Search implementation: retain all Jacobian pivot rows even after detecting a contradictory augmented row; do not prune merely for inconsistency. Keep a bitmask of realized label columns, initially containing unit anchor norm 1. Exactly 2n + popcount(mask) columns are active including fixed coordinates. Since no other columns appear, rank equals this number iff the homogeneous kernel is zero. Prune only when both inconsistency and full active-column rank hold, or if the cap/cardinality bound fails. Roll back newly created pivot rows, the mask, and inconsistency flag at branch exit. The two traversal directions process all 78 possible third-point roots and use distinct polynomial reduction implementations. They share the same DFS and elimination algorithm; they are complementary replays, not fully independent mathematical verifiers.

Local runs: g++ -O3 -std=c++17 <source> -o cap && ./cap 3 81 >survivors.txt 2>trace.txt. All exit 0 and all survivor files are empty (SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855). All maximum visited depths are 11 for the TARGET-17 search, not a general bound on smaller caps.

| source | DFS nodes | rejected extensions | trace SHA256 |
|---|---:|---:|---|
| f81_subfield_cap_mod9_reverse.cpp | 787520 | 6692229 | 6dfbdaed50e040d56e5d5cde801e50a3bace23b803fe8a735f1634de58e97f00 |
| f81_subfield_cap_odd_ramification.cpp | 837891 | 7218999 | 5ab475a3dada2384823932f00719f5eed014cea86a3321d02b13ab610a843d4f |
| f81_subfield_cap_odd_ramification_reverse.cpp | 869683 | 7404821 | d43bbf7aca71dfce23fb3dc70a941be2545ed54c570260873412e95ce3ef949a |

Last trace lines, respectively:
root 3 max 11 bad 6692229 leaves 0 nodes 78,2008,39924,466221,213078,50845,13389,1940,37,0,0,0,0,0,0,
root 80 max 11 bad 7218999 leaves 0 nodes 78,2002,39936,500329,228641,51972,13136,1760,37,0,0,0,0,0,0,
root 3 max 11 bad 7404821 leaves 0 nodes 78,2008,40335,515382,242769,53472,13662,1940,37,0,0,0,0,0,0,

Source SHA256 in same order: a25f10836940b91650199c9a632392630a65f7fffc4d594c962f0c459c1adfef, dad2199e0900626af5869989cf03849adf30b0faa31281595ebf4cf088fbab1d, 17024ea897aac6204574e7aaf81d7d3c9be4636cc9e775307d3c217b88732009.

This closes the last eight-label affine-plane representative for the order-17 equal-unit, odd-ramified split realization under the stated assumptions. Not a kernel proof. No action on ownership or upstream submissions. Native gates 48190538413, 48190538104, 48167687532, 48158284758, 48134849516, 48098854166, 48098854079, 48098854050, 48098488020 remain queued; 47717898983 completed successfully.
