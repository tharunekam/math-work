# Five old penultimate edges are impossible in the ten primary trees

## Statement and existing reductions

Assume a nineteen-site planar configuration determines exactly nine positive distances and at most one of them occurs on at most nineteen unordered pairs. Let D be the largest distance, L the second largest, E the complete set of twelve diameter endpoints, and U the remaining seven sites.

Consider one of the ten eleven-edge diameter trees with indices 747, 748, 752, 753, 755, 756, 760, 768, 769, and 774. The retained convex-chord contact census leaves exactly two permitted pairs of old L-contacts without a common diameter mate. The endpoint separation witness applies to every old pair. These conditions and the global twelve-site seven-distance exclusion are independent of the present primary twelve-endpoint rank search.

The diameter graph has at most nineteen edges, so D is rare. Every other distance, including L and the global minimum, occurs at least twenty times. The earlier charging argument gives H at least five, where H counts the old L-edges. We prove that equality is impossible, hence H is at least six.

If H equals five, the equality analysis gives two outsiders A with noncommon contact pairs and five outsiders C with common-mate contact pairs. Every outsider has exactly two old L-contacts. The two A outsiders are joined by the unique L-edge inside U. Each C outsider is isolated in the L-graph on U.

Every old pair is longer than 2(D-L)/sqrt(3). A common-mate outsider and its old diameter center are separated by a positive distance smaller than that bound. The twelve old points use at least eight of the nine global distances. Consequently all five common-mate displacements are the same global minimum t, which is absent from the old set. In particular, every old pair is strictly longer than t.

## Induced matching and the short displacement

The JSON receipt supplies an induced three-edge diameter matching for every one of the ten trees. Restricting the diameter graph to the six displayed endpoints gives exactly those three edges. Every other pair among the six points has length at most L.

The two A outsiders have mutual distance L and all their spokes to old endpoints have length at most L. Thus the existing ThreeMatchingGeometry.three_segments_edge_gap theorem applies to the induced triple and this outsider edge. Its conclusion is 4D² less than 5L². In particular, 3D² is at most 4L².

Normalize L to one. Choose a common-mate outsider as the origin. Its old center and its two old contacts can be written as

V = (t,0), C = (-h,b), E = (-h,-b).

Here h and b are positive, h²+b² equals one, and 4b² is at most one. The last bound uses the absence of diameter triangles in the old forest. The diameter equation is

D² = 1 + 2ht + t².

Thus h² is at least three quarters. ContactMinimumSingleton.small_gap_of_three_matching gives 2Dt less than one and 5t less than one. There is also a stronger rational bound from 4D² less than five and the existing common-mate estimate t less than 7(D-1)/6. These imply D less than 9/8, t less than 7/48, and 6t less than 7/8.

## A common-mate outsider has exactly one old minimum neighbor

Let W be another old point at distance t from the origin. If WC equals D, comparison with VC equals D and the equal t-radii gives VW at most 2bt, hence at most t. This contradicts old-pair separation. The same argument applies to WE. Therefore WC and WE are both at most one.

Write W = (x,y), and choose a diameter mate B = (r,z) of W. Its distance from the outsider origin is q at most one, and the triangle inequality gives D at most t+q. Since 2Dt is less than one,

q² is at least (D-t)² and is strictly greater than D²-1.

The two short bounds for W give hx+b|y| at most -t²/2. The two diameter bounds BC and BE give hr+b|z| strictly less than zero. Both W and B lie in the cone hx+b|y| at most zero.

For vectors of lengths t and q in this cone, their inner product is at least (b²-h²)tq. Since b²-h² is nonpositive and q is at most one, the inner product is at least (b²-h²)t. The relation h²+b² equals one, together with 0<h<1, gives b²-h² greater than -h. Hence

W dot B is greater than -ht.

It follows that WB² is less than 1+t²+2ht, which equals D², a contradiction. Thus each of the five C outsiders has only its designated old minimum neighbor.

The six scalar exports in ContactMinimumSingleton.lean at ecc4ff83cef705f230aea9968e5297cabbca1b18 package the cone, reflected-contact, small-gap, and exclusion calculations. Their coordinate-to-set transport and native compilation remain separately tracked.

## Every outsider has at most two old minimum neighbors

The parameters D, t, and h above are global. Let an arbitrary outsider u have old minimum neighbors W_i, and translate u to the origin. Each W_i has norm t.

Two such neighbors cannot share a diameter mate B. The equal D-spokes and the bound |B| at most one place their common projection onto B at absolute normalized height at least h. Their chord is therefore at most 2t sqrt(1-h²), which is at most t. This contradicts old-pair separation.

Choose a diameter mate B_i for each W_i. The mates are distinct, and every crossed W_i B_j distance with unequal indices is at most one. Ptolemy gives

D² is at most |W_i W_j| |B_i B_j| + 1,

so |W_i W_j| is at least (D²-1)/D. This is strictly greater than sqrt(2)t because

(2h+t)² - 2D² = 4h² - 2 - t² > 0.

The final inequality follows from h² at least three quarters and t less than one.

Suppose there are three minimum neighbors. Their pairwise dot products are negative. They surround the origin strictly, so positive barycentric weights lambda_i satisfy sum lambda_i equals one and sum lambda_i W_i equals zero.

Let Bbar be the corresponding weighted mean of their mates. The weighted variance satisfies

sum lambda_i |B_i-Bbar|²
= sum over i<j of lambda_i lambda_j |B_i-B_j|²
at most D²/3.

The inequality uses sum over i<j of lambda_i lambda_j at most one third. Centered weighted Cauchy, the zero weighted mean of the W_i, and |W_i| equals t now give

|sum lambda_i B_i dot W_i| at most tD/sqrt(3).

Averaging the three equal diameter equations and using |B_i| at most one yields

D² at most 1+t²+2tD/sqrt(3).

Comparison with D² equals 1+t²+2ht forces 3h² at most D². This is impossible because 3h² is at least 9/4 while D² is at most 4/3. Therefore every outsider has at most two old minimum neighbors.

The exact checker verifies positive barycentric identities on four rational surrounding triples and the centered variance and Cauchy identities on 62500 integer mate triples. Positive barycentric weights and the weighted three-mate contradiction now have source-complete Lean statements. Their native compilation and the remaining finite-set interfaces are tracked separately.

## Minimum-distance edges inside U

The five C outsiders contribute exactly five old minimum edges. The two A outsiders contribute at most four more. No old-old edge has length t. Since t occurs at least twenty times, the minimum-distance graph on U has at least eleven edges.

A minimum-distance graph has its straight-line planar embedding. Properly crossing minimum edges would force one of the four adjacent endpoint distances to be smaller than the minimum.

Every component with at most six vertices is outerplanar. Indeed, an interior vertex would be enclosed by a simple contact cycle on at most five other vertices. Each cycle edge has length t, while both distances from the interior vertex to its endpoints are at least t. The cosine rule bounds the smaller angle subtended by that edge by sixty degrees. Five such angular increments cannot have winding angle 360 degrees. This contradiction puts every component vertex on the outer face.

A nontrivial outerplanar component with m vertices has at most 2m-3 edges. Enumerating the partitions of seven shows that every disconnected minimum-distance graph on U has at most nine edges, with the largest bound attained by the partition six plus one. Therefore the minimum graph on U is connected.

A path between any two of the seven vertices has at most six edges. The stronger displacement bound 6t less than one gives every U-pair distance less than L. This contradicts the established A-A L-edge. Equivalently, the weaker bound 5t less than one suffices because a connected seven-vertex graph of diameter six would be the six-edge path and cannot have eleven edges.

Thus H equals five is impossible in all ten trees.

## Review and remaining formal transport

A separate geometry review checked the cone exclusion, the Ptolemy threshold, positive barycentric reduction, weighted variance, small-component outerplanarity, and final counting contradiction. The independent scalar source review confirmed all six ContactMinimumSingleton statements and their algebraic signs. The explicit matching witnesses and exact arithmetic checks are retained with this note.

This is a complete ordinary geometric exclusion under the stated global prerequisites. The general finite-set interfaces, native verification of the barycentric and weighted-variance Lean modules, minimum-contact graph planar transport, and final root theorem remain pending. Production application must retain these proof obligations explicitly.
