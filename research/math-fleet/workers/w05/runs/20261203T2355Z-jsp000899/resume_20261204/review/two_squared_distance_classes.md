# Two squared-distance classes over any real field

Let P be a finite set of n points in the real plane with no three collinear. Let S be its set of positive **squared** distances, so |S| also counts distinct positive distances. Let F be any subfield of the real numbers. Suppose S is contained in the union of two distinct multiplicative classes u F_{>0} and v F_{>0}, where u,v>0, and both classes occur. Then |S| >= floor(n/2).

There is no assumption that F is a number field, that the coefficients within each class are squares, or that the true lengths in a class have rational ratios. A configuration contained wholly in one F-class is **outside** this theorem. In particular it does not by itself settle configurations with arbitrary rational squared distances.

## Proof

The established finite real result handles n<=17. Assume n>=18. Color each edge by its squared-distance class. There is a monochromatic triangle: at any vertex in a six-site subset at least three edges have the same color; if no joining edge of that color closes a triangle with the vertex, the other three vertices themselves span a triangle of the other color.

Name the class containing this triangle's edges u F_{>0}, exchanging the two original names if required. Scale all squared distances by 1/u, i.e. apply the real similarity factor 1/sqrt(u) to the original configuration. Put lambda=v/u. The distinct classes imply lambda is not in F. In these coordinates all squared edges are in F_{>0} or lambda F_{>0}, and some edge of the second kind exists.

Use a vertex of the anchor triangle as origin and its other two displacement vectors as a real affine frame. Their Gram matrix G is positive definite and has entries in F by polarization. Every site's two frame coordinates X_i can be recovered with G inverse from its three squared distances to the anchors. The resulting coordinates have the form A_i+lambda B_i, with A_i,B_i in F^2. This statement includes the anchor coordinates, with B_i=0 there.

Some B_i is nonzero, since otherwise all squared distances would lie in F. For this site compare (A_i+T B_i)^t G (A_i+T B_i) with its prescribed squared distance to the origin, interpreted either as an element of F or as T times an element of F. The difference is a polynomial over F which vanishes at T=lambda and has nonzero quadratic coefficient B_i^t G B_i>0. Consequently lambda has degree exactly two over F. Its second conjugate lambda' is real: the sum of the two roots and the first root are real.

Place new sites in the same real affine frame at X'_i=A_i+lambda' B_i. The nontrivial F-automorphism of F(lambda) preserves every polynomial equality in the coordinates and G, so every squared edge formerly f in F_{>0} is unchanged and every edge formerly lambda f becomes lambda' f. Positivity of the Euclidean dot product forces lambda'>=0 from any such second-class edge. The conjugate is nonzero since lambda is nonzero and its irreducible quadratic has nonzero constant coefficient. Thus lambda'>0 and the new sites are pairwise distinct. The corresponding original and new lengths scale by precisely 1 or k=sqrt(lambda'/lambda)>0. Both factors occur and k!=1, so these labeled configurations cannot agree by a single similarity.

Apply the [two-factor length redrawing theorem](../concurrent_review/two_scale_redrawings.md). At least n-3 original sites are concyclic. This forces the desired global bound by the previously proved populated-circle result: in a failing candidate d<=floor(n/2)-1, an off-circle noncentral pin would imply 3(n-3)<=4d+2, impossible at n>=18. The all-circle and circle-plus-center cases satisfy the bound separately. This concludes the proof.

## Canonical field obstruction for any counterexample

Define the intrinsic squared-palette ratio field K=Q(s/t : s,t in S). For an arbitrary bipartition S=A disjoint-union B into two nonempty blocks, define F_AB=Q(s/t : s,t in A or s,t in B). Then F_AB is a real subfield of K. Fix representatives a in A and b in B. We always have K=F_AB(b/a). If F_AB were proper in K, the palette would use precisely two distinct F_AB-classes, and the theorem above would prove the original distance bound.

Therefore **in any counterexample F_AB must equal K for every nonempty bipartition**, including those that isolate a single squared-distance value. In particular no palette color can be the unique source of a new normalized field element; ratios among the other colors already generate the full intrinsic ratio field. More generally, erasing every cross-block ratio for either block of any partition does not reduce that generated field. This necessary condition is invariant under rescaling and does not assume algebraicity of K. It imposes no contradiction when K=Q and need not contradict many algebraic dependencies. It is not an unrestricted solution.
