# Exact geodesic multiplicities and the first horizontal sphere

For every odd n≥3 this gives an integer-divisor algorithm for three observables of the registered four-generator Cayley graph: the shortest odd return length, the number of words at that length, and the complete set of physical horizontal edges in the first sphere to contain one. It computes the same observables for the quotient by the two global signs. It never constructs a finite-group BFS. The bounded hyperbolic conjugacy-class parametrization is in 5e9f994eaf6a2f1a4d662011c0ed2bd41128a95d.

## Weighted shortest integral words

Give every projective geodesic weight z for each occurrence of the rotation s and weight 1 for the translations. At an oriented edge (g,gs), let distances be x,y and let p,q be the corresponding geodesic generating polynomials based at the identity. In the positive four-endpoint charts of 96a6c76d892ddf5db67966e886270fde8032c8bb the two outward updates are

    L: (x+1,x+2;  p, z(p+1[y=x−1]q)),
    P: (y+2,y+1;  z(q+1[x=y−1]p),q).

The initial pair is (a,1−a; zᵃ,z^{1−a}). A final s endpoint selects the second coordinate, otherwise take the first. To prove the L rule, orient the new hexagon's length-five outer path from g to gs. The first new endpoint lies one translation away from g and every geodesic enters there from g. The second endpoint is reached by a length-two path from g with one rotation or by the disjoint length-three path from gs with one rotation. The latter ties exactly when y=x−1. The alternatives have different final edges, so their weights add without overcounting. Interchanging sides gives P. Other branches attach only to an already present rotation edge and cannot shorten or duplicate a geodesic, because the direct edge is its unique length-one connection.

Thus p(1) counts projective shortest words. At every nontranslation integral target each projected geodesic contains a rotation. Assign S or S⁻¹ independently at each such position and exactly half the choices reach each of the two signed lifts. Each signed lift therefore has p(2)/2 shortest words. The exceptional Tᵏ and −Tᵏ have signed distances |k| and |k|+2. Repeating the same positive letter more than twice simply translates the distance pair at each further step and leaves the polynomial pair unchanged. Thus ordinary Euclidean division to recover the runs suffices even for very large entries.

## All based hyperbolic lifts at the shortest odd length

Let the shortest odd return have length ℓ. Each representing integral projective word is itself an integral geodesic of length ℓ: a shorter word has the same parity by reduction to S₃ and would supply a shorter odd modular return. A hyperbolic lift is represented by the unique sign with positive trace. Its matrix is [[e+nx,nq],[nr,e+ny]] with e=±1, x+y=kn and qr=xy+ek as in the length-spectrum theorem, but x,y,q,r may now have either sign. The word-length operator-norm bound is α^{ℓ+1} for a based word, by splitting off its translation runs. This bounds each entry. The cyclic trace cutoff remains α^ℓ+α^{-ℓ}, since the based shortest word has minimal conjugacy length. Enumerate all admissible x,y and signed divisors q,r with those bounds. The factor product qr cannot vanish because a triangular determinant-one integer matrix has trace ±2. For each matrix retain precisely those at exact integral length ℓ from the four-endpoint formula. Positive trace fixes the projective sign uniquely. For odd n exactly one of the two signed lifts reduces to the identity.

The possible shortest parabolic returns have ℓ=n. Their only words at that cost are Tⁿ and T⁻ⁿ. Indeed the cyclically reduced free-product form of a conjugate of t^{±n} has n order-three syllables. A word of length n containing a rotation has fewer than n such syllables even before reduction. Thus no translated conjugate contributes other words at that length. Sum the weighted integral counts over the enumerated hyperbolic endpoints and add these two at the parabolic tie.

## Recovering every physical horizontal matrix edge

Put h=(ℓ−1)/2. In any undirected Cayley graph a shortest odd closed walk has geodesic half-arcs of length h. If a half-arc had a shorter path of the same parity, replacing the arc would shorten the odd return. If the shorter path had the opposite parity, adjoining the reversed original half-arc would already produce a shorter odd return. Conversely a horizontal edge at depth h with shortest paths from the root to its endpoints gives an odd return of length 2h+1. Therefore this is the first possible horizontal layer, and the midpoint edge set of these words is precisely its actual horizontal graph.

For each computed based integral endpoint M, walk the finite chain of hexagons through its positive normal chart. At oriented g the chosen cell has vertices g,gs,gt,gts,gP,gst⁻¹ with P=st⁻¹s. Every integral geodesic to M stays in this chain. In a side branch it would have to return to one of the endpoints of the attaching rotation edge, which gives either a backtrack or an avoidable route longer than that edge. Collect each projective vertex U in the chain with d(U)=h, and each adjacent V with d(V⁻¹M)=h. In the signed group try the possible lifts of U and each of the four marked steps to V, using the signed integral distances for both legs and the sign of M that reduces to the identity. Reduce these unordered edges modulo n and deduplicate. At a parabolic tie also include the edge Tʰ to T^{h+1}. This visits the physical matrices themselves and recovers each first horizontal edge regardless of how many different integral shortest words it admits.

## Uniform transfer to the signed horizontal graph

Let t_h,s_h be the numbers of projective first-horizontal translation and rotation edges. Replace each vertex by both signed lifts, each translation edge by its two parallel lifts, and each rotation edge by the four edges between its two pairs of signed endpoints. Delete the negative pure translation −Tʰ or −T⁻ʰ exactly when its projected point has a unique pure geodesic type and lies in this first sphere. The result, after dropping isolates if the vertex list is restricted to incident vertices, is precisely the signed first-horizontal graph.

Indeed any signed horizontal edge there projects to a minimum odd projective return, so the projected halves are both geodesics at depth h as just proved. Conversely any edge of the lifted graph whose endpoints genuinely lie in the signed sphere is a horizontal edge. The only way one lift of a projective depth-h point is missing is when all length-h spellings omit rotations. A pure geodesic must consist only of T, or only of T⁻¹. Since h≤(n−1)/2, these can exclude at most the two indicated signed points. A removed vertex has signed degree at most four. In particular

    2t_h+4s_h−8 ≤ number of signed horizontal edges ≤ 2t_h+4s_h.

## Exact comparisons

Source for geodesic weights: 83a5704512245b631bc7493d7b0e308408b761fd. Source for based multiplicities: 9c36209fdbf710aea842979a2b9f932c28ac38fc. Source for full matrix midpoint edges: 5592de94404ae8c018233e4f7e84e6044dfc2a3a. Exact results d264e614c01283a386818ebe1dfe6e6c249b9cc5 contain 76 separate comparisons with the physical midpoint BFS at 549ba7a0b098413f5f7fd3b1a4e45b93e9907933. Every compared girth, signed and projective edge count, and signed and projective word count agrees.

For example at n=119, ℓ=39, and the 228 based integral hyperbolic endpoints account for 16,380 projective and 24,600,576 signed shortest returns. At n=257 the physical arithmetic reconstruction gives 68 projective edges on 126 incident projective vertices and 178 signed edges on 252 signed incident vertices, all at radius 21. At n=1009 the 268 integral endpoints at length 53 account for 11,448 projective and 333,447,168 signed shortest returns.
