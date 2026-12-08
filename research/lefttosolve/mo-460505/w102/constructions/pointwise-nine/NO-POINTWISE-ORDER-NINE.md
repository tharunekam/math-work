# No order-nine subgroup fixing a host pointwise

**Theorem.** A regular ternary translation witness to MO 460505 at (v,k,m)=(2187,3,27) cannot have a linear automorphism subgroup of order nine fixing any vector host pointwise. In particular every pointwise host stabilizer has order at most three. If the linear automorphism group has order nine, it acts nontrivially on each invariant host, with kernel of order three. This does not yet exclude the order-nine case with nontrivial action on an invariant host, nor asymmetric translation witnesses, nor the unrestricted existence problem.

Prerequisites: FIXED-HOST-SYMMETRY-BOUND.md at 82356e0fb8d1ed963b4b053f14c9c38febde2c4c; ORDER-THREE-RANK-ONE-EXCLUSION.md at 989bd4b2fab259f20c34c0b975f075d52412459f; order3-rank-two/NO-SATURATED-SECTION.md for the weighted hyperplane inequality; and host-fiber-packing/HOST-WEIGHT-26.md for the 109 hosts and multiplicity formula. In particular each nonidentity linear automorphism has order three, fixed space a three-dimensional host, and Jordan type (3,3,1). The 112 short projective directions form a cap, each host contains four shorts, and the multiplicity of a projective point is 1+3w(p), where w is a nonnegative integer weight supported on the shorts and sum w=108.

## 1. The field pencil is forced

Suppose K is a subgroup of order nine fixing a host H pointwise. It is elementary abelian by the fixed-host theorem. Let W=V/H, dim W=4. For each k write A_k for its induced nilpotent part on W. For k!=1, A_k has rank two and square zero by Jordan type (3,3,1). The A_k commute and (A_k+A_l+A_k A_l)^2=2 A_k A_l, so all products A_k A_l vanish. Therefore k -> A_k is additive. Fix g!=1 and put D=im A_g=ker A_g. Every nonzero A_k has image and kernel D, by the product identity and the rank-two condition.

Let E be the inverse image of D in V. Applying k-I to a lift of d in D gives a well-defined linear map B_k:D->H, injective for k!=1 since ker(k-I)=H. These maps are additive in k. Regard A_k also as maps T=W/D -> D. Commutation on V gives B_k A_l=B_l A_k. Identify T with D via A_g and D with the two-dimensional image A=B_g(D) via B_g. Then all A_k and B_k are represented by the same two-by-two matrices, with images of B_k in A. The pencil contains I and a matrix M with no eigenvalue in F3, because M-cI is invertible for every c in F3. Thus F3[M] is the field F9. Identify each of T,D,A with F9, and parameterize K by u in F9 additively; the maps in the pencil are multiplication by u.

Choose complements and coordinates (a,z,j,t) in F9 x F3 x F9 x F9. The group action has the form

    k_u(a,z,j,t) = ( (a,z)+(u*j,0)+C_u(t), j+u*t, t ).

Here C is F3-linear in t, and the group law gives C_(u+v)(t)=C_u(t)+C_v(t)+(u*v*t,0). Consequently L_u(t)=C_u(t)-(2*u^2*t,0) is bilinear over F3 in u,t.

## 2. Three normal forms suffice

Every F3-bilinear map F9 x F9 -> F9 is uniquely a sum of multiples of ut, ut^3, u^3t, u^3t^3. For instance fix t and use the unique linearized form a(t)u+b(t)u^3; each coefficient is again F3-linear. Uniqueness follows because a nonzero polynomial of degree at most three cannot vanish at all nine field elements. Scalar-valued bilinear maps similarly have the form Tr(alpha*ut+beta*u^3*t), using the nondegenerate trace pairing.

The linear coordinate changes j -> j+R(t) and (a,z) -> (a,z)+S(j) alter L by S(ut)-(u*R(t),0). The coefficients of ut and u^3t^3 in the F9 component can be removed by S, and ut^3 by R; the scalar trace term Tr(alpha ut) can be removed by the scalar component of S. Hence the action is conjugate to

    k_u(a,z,j,t) =
      (a+u*j+2*u^2*t+lambda*u^3*t,
       z+Tr(beta*u^3*t), j+u*t, t).

If beta!=0, shear a by e*z. This changes the coefficient lambda by e*beta, and introduces only the removable term e*beta^3*ut^3. Choose e=-lambda/beta and then scale a,j,t simultaneously by beta. This yields (lambda,beta)=(0,1). If beta=0 and lambda!=0, reparameterize by u'=lambda*u and scale j by lambda and a by lambda^2. This yields (1,0). The remaining case is (0,0).

The quadrangle Q in H is arbitrary among the 234 projective caps of size four. For beta=0, linear changes on H of the form (a,z)->(c*a+e*z,s*z), for c!=0 and s!=0, and field conjugation a->a^3, extend to conjugacies preserving the chosen normal form. Indeed simultaneous scaling of a,j,t by c, independent z scaling, shear a by e*z (z is unchanged by K), and simultaneous field conjugation work. For beta=1 we use the same group without the shear: the change (a,z,j,t)->(c*d^2*a,s*z,c*d*j,c*t) reparameterizes u'=d*u and sends beta to s*beta/(c*d^3), while lambda goes to lambda/d. For any desired a-scaling C and z-scaling s, choose d=s/C and c=C/d^2. Thus this preserves (0,1). Field conjugation also preserves it. These are actual equivalences of the ambient structure, so quadrangle orbit representatives suffice. The exact partitions have respectively 5,5,21 classes for (0,0),(1,0),(0,1).

## 3. Complete local domain and cross-chart restrictions

For each nonidentity k, a short outside H cannot belong to ker(k-I)^2, because its three g-images would be three distinct collinear projective points. In the field pencil this kernel is precisely E={t=0}. Therefore all 108 exterior shorts have normalized t in the four projective representatives 1,i,1+i,1-i of F9, where i^2=-1. Each K-orbit has nine points and precisely one normalized representative with j=0. Its offset r=(a,z) at j=0 determines its points by

    (r+C(u,t), u*t, t),
    C(u,t)=(2*u^2*t+lambda*u^3*t, Tr(beta*u^3*t)).

There are exactly twelve orbit labels in total, distributed among four charts. In a fixed chart put S_t={(t*u^2,0):u!=0}; it has four nonzero vectors and is closed under negation. Distinct labels cannot have difference direction in Q, by taking j=0, nor in S_t, by taking one label twice at two different u and a second label at the third u in an affine three-term progression. Three distinct labels cannot have sum zero (same u), nor sum in S_t (distinct u in a progression). Indeed the sum of the three C terms in the latter case is (d^2*t,0) when the u progression has nonzero step d; the linear terms cancel. These are necessary restrictions regardless of lambda,beta.

The verifier recursively enumerates all increasing subsets of the 27 possible labels using exactly the preceding pair and triple constraints. It has slots for sizes zero through four; an admissible five-set would raise an exception before completion. Every run completes, proving every chart has at most four labels.

For each triple of different charts there is a unique dependence with nonzero coefficients in F3, up to common sign, normalized by first coefficient 1. Let these coefficients be epsilon_i. A collinear triple of exterior shorts must satisfy sum epsilon_i*u_i*t_i=0 and sum epsilon_i*(r_i+C(u_i,t_i))=0. For each chart triple the forbidden signed label sums are thus calculated by setting the first j=0 and ranging over the nine possible last j, with middle j forced. This is sufficient as a necessary test; the verifier independently checks equality with the forbidden set obtained from all 9^3 u-triples satisfying the j dependence, for every normal form and chart triple. (Simultaneous K action preserves a vector relation, which also explains why restricting first j to zero loses no constraint.) No pair of different charts is collinear with a point of H or with a third exterior point in one of those same two charts.

Since the total is twelve and each chart contains at most four labels, the two largest charts have sizes three or four. Translation of all offsets in each of those two charts independently preserves the conditions: the translations extend to one linear map from the two-dimensional t-space to H, and adding this map commutes with K. Normalize both chart masks by taking the least of their 27 translates. The other two charts retain their full, unnormalized domains.

Enumerate all six choices of the two largest charts and all four possible ordered size pairs, allowing ties and deduplicating identical four-mask tuples. For each normalized pair, form the allowed label masks in each remaining chart by the relevant forbidden sums. For each remaining size pair with total twelve and neither size exceeding the second-largest size, enumerate all locally admissible subsets of the allowed masks. Check the two other chart triples by the same exact pair-mask procedure. This exhausts every necessary cap up to the stated coordinate changes; it does not presume that the finite geometry exists or that any cap is a host decomposition.

## 4. All remaining candidates fail exact weighted incidence

Each hyperplane has 364 projective points. Each of the 109 vector hosts meets it in four or thirteen projective points. If b hosts are contained, summing multiplicities gives

    364+3*sum_(p in hyperplane) w(p)=436+9*b,

so its weight is at least 24. Because K is a subgroup of actual geometric automorphisms, the multiplicities and thus weights are constant on its orbits. There are sixteen variables: the four fixed quadrangle weights (multiplicity one), and the twelve exterior orbit weights (multiplicity nine).

For each surviving normalized tuple the certificate archive gives a nonempty list of hyperplane normals f with positive integer multipliers c_f. Normals are encoded in little-endian base three, in coordinate order (a0,a1,z,j0,j1,t0,t1). For a group G of physical directions (a fixed singleton or a nine-element orbit), define b_G=sum_f c_f*|G intersect ker f|. Let B=max_G ceil(b_G/|G|). The verifier checks exactly

    24*sum_f c_f > 108*B.

The left side is at most sum_G b_G*w_G, while this latter quantity is at most B*sum_G |G|*w_G =108*B. This is an integer contradiction. If B=0 the certificate simply gives an empty hyperplane. Nonnegative real invariant weights would already be impossible.

Results, by normal form and quadrangle representative in little-endian H encoding a0+3*a1+9*z (all unlisted classes have zero candidates):

| (lambda,beta) | Q | retained four-mask tuples |
|---|---|---:|
| (0,0) | 1,3,9,13 | 324 |
| (0,0) | 1,9,12,16 | 162 |
| (0,0) | 9,10,12,13 | 162 |
| (0,1) | 1,3,10,12 | 162 |
| (0,1) | 1,10,12,15 | 162 |
| (0,1) | 10,11,12,15 | 162 |

Total 31 quadrangle/normal-form classes, 1134 distinct retained normalized tuples within classes (not a count of inequivalent caps). Two have empty hyperplanes; 1132 have positive-bound exact dual certificates. Every one is excluded. The earlier exploratory SciPy LP was only used to discover dual multipliers; the archived standard-library verifier does not import NumPy, SciPy or an optimizer, and checks the integer inequalities on individually regenerated physical points. It checks the complete catalogue against the certificate list, including count, ordering and absence of extra classes. A separate physical vector-pair diagnostic also verified that all 1134 tuples are caps and that their secants cover all 1093 projective points. Completeness of the cap by itself would therefore not suffice.

## Reproduction and receipt

    python verify-pointwise-nine.py

Exit zero. Source commit 1da5c32336d5e3400154ddcf7576272858f4c1de, blob 26daa66571b6ac5f0e45ad89e4eb2367f777301a, SHA256 22b51fa163b11375def14d4db8e86c28328ed156ea796ec8d03d86618e10617e. Certificate archive commit 1fcfca3edd649e06c5439be44f018cefdf5c07cb, blob 75af5615fd83ae0b5fc2b8a3c924f4d1abdccf17, SHA256 81bdb01e12453556fd45796111d0d2b55a9b1585ae9dc86c3965432577999e46. Both remote blobs equal the executed local blobs, with exact read-back content equality. Stdout SHA256 a6424cb1d600eef5cd1d2491ddba1d1b14a59552f125f935e48f4318e144f933. The archive is gzip-compressed canonical JSON encoded in base64 (only 1352 base64 characters plus newline).

This proves the pointwise order-nine exclusion in the stated translation model. The remaining group-of-order-nine case is a group with an invariant host on which its image has order three. It has four distinct fixed hosts (one for each order-three subgroup), sharing a common fixed vector line: equality of any two fixed hosts would imply pointwise stabilization by the whole group, now excluded. No new Lean kernel verdict, root submission or upstream merge is asserted. No signed construction interval or W124 assignment was modified.
