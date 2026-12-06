# No linear automorphism group of order 27 and exponent three

This is a conditional theorem about the regular F_3^7 translation model with parameters (2187,3,27), extending the common-fixed-line exclusion and GLOBAL-GROUP-BOUND.md at 9def93ef26bfa5577bcae2c554d89c7cad5363e9. It does not settle the unrestricted existence problem.

Suppose G has order 27 and exponent three. All nonidentity elements have the same fixed host H (dimension three), by the preceding group-bound theorem. Every element fixes H pointwise. Write W=V/H. For g in G define N_g=g-I, factoring as an injective linear map n_g:W->V for g!=1, and let B_g:W->W be the induced quotient difference. Since N_g^3=0, its square has image in Fix(g)=H, hence B_g^2=0. Moreover B_g!=0 for g!=1 by the earlier exclusion of nonidentity square-zero unipotents on V.

Choose a central z of order three. For any g!=1, commutativity with z gives n_z B_g=n_g B_z. Both n_z and n_g are injective, so ker B_g=ker B_z=:K. As each B_g^2=0, im B_g is contained in K. Consequently all B_g B_h=0. The quotient action is injective, since an element acting trivially on W would have N_g^2=0. Its image is abelian, so G is elementary abelian of rank three, and the maps B_g form a three-dimensional additive space of maps W/K->K, each nonzero map injective.

The common rank r is 1 or 2. If r=2, dim K=2, and evaluating the three-dimensional space of maps at any nonzero vector of W/K injects it into K, impossible. Thus r=1 and dim K=3. Choose e in W outside K. Evaluating at e identifies G additively with K: write g_a for the element whose B_g(e)=a. Set E to the inverse image of K in V, a six-dimensional subspace.

For v in E with image k in K, N_{g_a}v belongs to H, and depends only on k because H is fixed pointwise. Write it A_a(k). These maps K->H are linear in k, additive in a (composition adds the differences on E), and invertible for a!=0 (injectivity of n_g). Commutativity on a lift of e shows A_a(b)=A_b(a). Thus A is a symmetric bilinear division multiplication between the two three-dimensional spaces K and H. No classification of semifields is needed.

## Direction and host count in E

Every projective direction of E outside H is nonshort: for any nonidentity g its three translates under g are distinct and collinear in projective space because N_g^2 v=0 and N_g v!=0. Thus E contains exactly four shorts, those of H. All other hosts intersect E in vector dimension two (a host contained in E would have all four shorts in H and so coincide with H). They intersect H in dimension at most one; any direction in that intersection must be short by uniqueness of the host of a nonshort direction.

Let c be the number of the 108 other hosts meeting H in a short direction. Counting nonshort directions in E using their unique hosts gives 364-4=9+4*108-c, so c=81. There are exactly 27 hosts disjoint from H projectively. They have trivial G stabilizer: a nontrivial setwise stabilizer cannot fix such a host pointwise, and its nontrivial local cyclic automorphism has a fixed short direction in H. Hence the 27 form one G-orbit.

The projective directions of E outside H split into thirteen G-orbits of length 27, indexed by the projective directions k of K. Indeed normalizing a nonzero representative k, the lifts in E differ by the 27 vectors of H; g_a adds A_a(k)=A_k(a), which runs bijectively through H. The intersection with E of a host disjoint from H projects injectively to a two-dimensional subspace L of K. The orbit of 27 such hosts consumes all four direction-orbits indexed by the projective line of L, since each member contributes one nonshort direction to each and no nonshort can belong to two hosts.

For each of the nine projective directions k of K outside L, its orbit of 27 nonshort directions must be covered by the hosts meeting H in a short. Each of these contributes exactly three directions to exactly one such orbit, because its two-dimensional intersection with E has one-dimensional intersection with H. Consequently precisely nine hosts cover that orbit. Each set of nine is G-invariant. The stabilizer of a host injects into its local cyclic group of order three (an element fixing a host pointwise would fix exactly H). Its orbit has size at least nine. Thus these nine hosts form a single orbit with stabilizer of order three.

Pick such a host U over a projective direction k, and its nonidentity stabilizer g_a. For v in U outside E, its quotient in W has nonzero e-coordinate t. Then N_{g_a}v has quotient t*a and belongs to U intersect E. It follows that <a>=<k>. Also N_{g_a}^2v=t*A_a(a) is a nonzero vector of U intersect H. Hence the short direction in H on this host is precisely <A_a(a)>. Each of the nine distinct projective directions outside L must therefore map into the four short directions of H by the square map.

## The square map is injective on projective directions

Suppose A_a(a)=A_b(b) for projectively distinct a,b. Symmetry gives A_{a-b}(a+b)=0 with both arguments nonzero, impossible. The only other way for the projective squares to agree over F_3 is A_a(a)=-A_b(b). Then the linear map M=A_a^{-1} A_b of K sends a to b and b to -a. Their two-dimensional span is invariant. Its one-dimensional quotient gives a linear factor of the characteristic polynomial over F_3, so M has an eigenvalue lambda in F_3. But A_b-lambda*A_a=A_{b-lambda*a} is invertible, contradicting that eigenvalue. Thus the projective square map is injective.

Nine distinct inputs cannot map injectively into the four shorts of H. This contradiction eliminates the order-27 exponent-three group, without enumerating a semifield or a cap.

This is an ordinary mathematical proof, not yet a Lean kernel result. The order-27 case with order-nine elements is not excluded here; smaller symmetry groups and asymmetric translation candidates also remain open. No hosted search reservation was modified.
