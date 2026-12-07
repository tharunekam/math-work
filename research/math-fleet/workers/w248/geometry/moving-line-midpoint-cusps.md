# Moving primitive-vector cusp fibres at almost all moduli

Let Cₙ(u,v)={g∈SL₂(ℤ/n):g v=u} for primitive integral column vectors u,v. Each Cₙ(u,v) has exactly n original signed matrices. The density-one bilateral midpoint bound extends to these fibres even when their two primitive vectors have heights growing as powers of n. At radius floor(6.90 log n), for example, all but O(N^0.999932) n in [N,2N] satisfy both assertions below.

* For **every** primitive u,v with Euclidean norms ≤N^0.00560, the radius ball meets Cₙ(u,v) in O(n^0.999932) points. The allowed vectors need not have short integral spellings.
* The original individual signed sphere at the specified radius has ≫n^1.02780 points. Its exterior contains ≫n^1.02780 distinct points within a union of fibres using vectors of height at most N^0.00695.

At 6.80 the rank lower bound is ≫n^1.0900, at 6.93 it is ≫n^1.00920, and at 6.944 it is ≫n^1.00052 on sets of density one. The certificate lists nine cutoffs, with an explicit exceptional and per-fibre power saving for each. Here and below big-O constants can be taken uniform in the small primitive vectors.

## Replacing the marked row by a long column of its matrix

Use the setting and notation of symmetric-line-midpoint-cusps.md. Cutting a signed spelling for g in the middle produces x=P⁻¹u and y=Q⁻¹v, both of marked matrix cost ≤m=ceil(c log(2N)/2)+2, with x≡y mod n. When x=y this gives a genuine integral solution; at most O(m) distinct integral solutions of marked length ≤2m exist by the stable length of parabolics, as in midpoint-cusp-fibres.md. For x≠y size-order the vectors, allowing u,v to switch roles. Let H≤N^0.04 bound both input lengths.

The row x now need not have bounded digits. Instead take a longest column p of the actual integral half-matrix M=P⁻¹ producing x=Mu. Writing W=||x|| and L=||p||, one has L≍||M||≥W/(O(H)). The absolute determinant |det(x,p)| is at most H since M is unimodular. After a possible sign, the angular distance from x to p is O(H/(WL)), hence O(H²/W²), whenever W≫H. The primitive column p has all its continued-fraction digits bounded by O(m+1) up to a signed octant, by its actual ≤m marked word. The same reasoning applies separately to the other endpoint.

For every integral h of norm ≍Z with Z≪L such that h is not parallel to p, its determinant with the long column is ≫L/((m+1)Z). Decomposing x into its parallel and perpendicular projections to p therefore gives

    |det(x,h)| ≫ W/((m+1)Z) − O(H Z/L).

In the applications below Z≪X/N≪N^0.09, where X is the larger of the two endpoint sizes. Indeed X≪HN^{(6.94485/2)log α+o(1)}<N^1.09. At the larger endpoint W=X≫N, L≫W/H ensures Z≪L and (m+1)H²Z²≪W². The error term is negligible and h cannot be a nonzero multiple of p. Applying this first to the direction z of x−y, one obtains T=|det(x,z)|≫N/(m+1). The parallel case x,y would force y=−x by primitivity and n|2x, impossible at n>2. Since T≪YZ and Z≪X/N, the smaller endpoint has Y≫N²/((m+1)X)>N^0.90. Consequently exactly the same determinant estimate also applies at W=Y. This proves, for differences of two directions as well, the two separated direction counts O((m+1)TZ/X) and O((m+1)TZ/Y) used in the bilateral proof.

At angular prefix crossover W/√T, the positive long-column run word for p still has the required prefix: its final denominator is ≍L≫W/H≫W/√T, while each digit is O(m+1). Its angular interval may be enlarged by O(H²/W²), which is o(T/W²). Thus every marked image x is in an interval of width O(T/W²) depending only on the long-column prefix, and for each fixed line there are O(1) partners in the interval. The actual prefix norm is still ≫W/√T. The remaining suffix norm is at least a constant times

    L / ((m+1)W/√T) ≫ √T/((m+1)H).

Use the signed positive run decomposition of M to count full endpoints. In that decomposition, up to the finite endpoint orthogonal coordinate changes, a longest column is the final convergent of the whole positive run string: the continued-fraction matrix has its last and immediately previous convergents as columns, with the former coordinatewise dominating the latter. Reversing/transposing before taking a column just permutes the allowed orientations. Prefix and suffix costs sum to ≤m+O(1). Thus the only power-of-N loss relative to symmetric-line-midpoint-cusps.md comes from replacing √T by √T/H in the suffix moment. A fixed primitive image gives at most O(m) choices for its marked half-matrix, as previously, uniformly in the input primitive vector.

## Aggregate and simultaneous estimates

With η_x=17.2918 and η_y=15.3480 as in the preceding proof, put K=(η_x+η_y)/2=16.3199. For **each fixed pair** u,v of height ≤H and every dyadic N, the total count across the moduli is therefore at most

    O(Nm) + N^(E(c)+o(1)) H^K,

where E(c)=2.54288210c−15.65995. All constants and subpower terms are uniform in the vectors. The orientations with the larger endpoint on the other side obey the same bound. There are O(H⁴) possible pairs. If H=N^t and E(c)+(K+4)t<2, summing the nonpure bound gives, at all but O(N^(1−δ)) levels, at most O(n^(1−δ)) nonpure hits **for each pair simultaneously**, whenever 2δ<2−E(c)−(K+4)t. For the pure O(m) count retain its pointwise bound instead of summing it. Sets of dyadic exceptional levels with a fixed power saving have density zero even relative to the primes.

If E(c)+Ks<2 for H=N^s, then except on O(N^(1−δ)) moduli, the total number of ball incidences, summed across all eligible pairs, is O(H⁴ n^(1−δ)), as long as 2δ<2−E(c)−Ks. In first-quadrant height shells ≍H there are ≫H⁴ pairs and hence ≫nH⁴ missed incidences. The explicit fibre-intersection estimate in midpoint-cusp-fibres.md bounds double counting by O(H⁶τ(n))=o(nH⁴): determinants of these small vector pairs agree as integers and the number of possible shared completions is at most gcd(det(v,v′),n). It follows that the complement contains ≫nH⁴ distinct original points in these fibres. Signed expansion, together with the integral injective subball of cardinality n^(1.61…−o(1)), bounds the individual sphere by the same lower order throughout the listed cases.

The plain integer program verify-moving-line-cusp-pressure.mjs checks both strict numerical margins against the previously certified six moment contractions. In its table, heights are expressed relative to N, and 'savingPerMillion' is a valid common δ for both displayed exceptional conclusions. No geometric condition is imposed on the other matrices in the shell.
