# Fixed hosts and the linear symmetry group at (2187,3,27)

**Theorem.** In the regular ternary translation model of MO 460505, the linear automorphism group G has order dividing 27. Every nonidentity element has fixed space equal to a 27-point vector host, with Jordan blocks either (3,2,2) or (3,3,1). No subgroup of order 27 fixes a host pointwise. If |G|=27, G is nonabelian of exponent three, and on a G-invariant host its restriction has order three and kernel of order nine. In particular every abelian subgroup has order at most nine.

This is an independent restriction of the entire translation family, not an unrestricted existence result. Use EXTENSION-112.md, PROJECTIVE-TRIANGLE.md, LINEAR-AUTOMORPHISM-OBSTRUCTION.md and ORDER-NINE-AUTOMORPHISM-EXCLUSION.md (the latter pinned at d2640d7c4a8bfbd1584d19b11807790438a3aeff). These give the 112 short directions forming a projective cap S, the 109 vector hosts each containing four shorts, the cyclic order-three linear host stabilizer, and the fact that G is a 3-group of exponent three.

## 1. Fixed spaces are exactly hosts

Let g be nonidentity and N=g-I. Then N^3=0, so its fixed vector space F has dimension d with 3<=d<=6. In the geometric incidence structure, F is closed under taking the third point on a line: the third point of the line through two fixed points must be fixed by uniqueness. Every triangle hull with vertices in F therefore lies in F. Since |F|>=27, F contains a noncollinear triangle, and all its noncollinear triangle hulls are 27-point planes. Write v=3^d. Every line in the induced Steiner system on F lies in (v-3)/24 planes: the planes through that line partition the points outside it into sets of size 24. Every point lies on (v-1)/2 lines, and each plane through that point contains 13 such lines. Hence the number of planes through a point is (v-1)(v-3)/(26*24). Both counts must be integral.

For d=4,6 the first count is nonintegral. For d=5 the first count is 10 and the second is 2420/26, nonintegral. Thus d=3, and F itself equals the hull of any noncollinear triangle in F because both have 27 points. It is a vector host. The only partitions of seven into three parts each at most three are (3,2,2) and (3,3,1). Burnside's lemma for G acting on the 2187 vectors gives the orbit count 27+2160/|G|; since |G| is a power of three, it divides 27.

## 2. Structure of a host-pointwise subgroup

Since 109 is 1 modulo 3, the action of G on hosts has a fixed host H. Let K be its pointwise stabilizer in G, so [G:K]<=3. In fact the following argument applies to any 3-subgroup K fixing any vector host H pointwise. Every nonidentity k in K has fixed vector space exactly H by part 1. Put W=V/H, of dimension four. The quotient action is faithful: an element in its kernel has (k-I)V contained in H and (k-I)H=0, hence (k-I)^2=0. Such an element is identity by the earlier square-zero obstruction.

A 3-group on W has a nonzero common fixed vector w, since the number 3^4-1 of nonzero vectors is not divisible by three and every orbit size is a power of three. Choose x lifting w. The evaluation map k -> kx-x belongs to H and is a group homomorphism into its additive group, since K fixes H pointwise. Its kernel is trivial because x is outside H and the fixed space of any nonidentity k is H. Therefore K is elementary abelian.

Suppose, for contradiction, |K|=27. On W write A_k=kbar-I. Because (k-I)^3=0 and its kernel is H, (k-I)^2 V is contained in H; hence A_k^2=0. All A_k commute, since K is abelian. For k,l the square of A_(kl)=A_k+A_l+A_k A_l is 2 A_k A_l, so A_k A_l=0. Thus k -> A_k is additive and every image is in D, the common fixed vector subspace of K on W.

If a projective direction s in S outside H has a quotient line stabilized by a nonidentity k, unipotence implies k fixes the quotient representative, so k y=y+h for a representative y of s and some h in H. We have h!=0 since y is outside H; k^2 y=y+2h. Their three distinct projective directions are collinear, contradicting the cap. Consequently each short direction outside H projects to a projective quotient line with trivial K stabilizer. In particular for some w outside D the map k -> A_k w is injective into D. As |K|=27 and the quotient action is faithful and nontrivial, dim D=3. This map is onto D. The projective directions of W outside D have unique representatives in the affine chart w+D, on which K acts regularly. There are exactly 27 such directions. No short outside H projects into D.

## 3. Square directions of a symmetric division tensor

Identify K with the additive group of D by k -> A_k w; write k_u for the element corresponding to u in D. For v in D choose any lift vtilde to V and define B(u,v)=(k_u-I)vtilde in H. This is independent of the lift since K fixes H. It is bilinear: on the inverse image of D each k-I maps into H and annihilates H, so the product term in k_u k_v-I vanishes there. It is symmetric because the commuting operators (k_u-I) and (k_v-I) applied in either order to x, a lift of w, give B(u,v) and B(v,u), respectively. For u,v nonzero, B(u,v)!=0 by the fixed-space property of k_u. Thus B is a symmetric bilinear map between two three-dimensional F_3 spaces with no zero divisors.

Here is a general elementary fact about such tensors: the 13 nonzero squares B(u,u), indexed by projective directions u (since B(-u,-u)=B(u,u)), are distinct, and their negatives are disjoint from them. Equality B(u,u)=B(v,v) implies B(u-v,u+v)=0, hence u=+/-v. For the negative claim suppose B(u,u)=-B(v,v) for nonzero u,v. They are independent since the only nonzero scalar squares in F_3 are one. Identify H with D by the inverse of the invertible map z -> B(u,z), and use the resulting commutative multiplication on D, with identity u and no zero divisors. Then v*v=-u. The two-dimensional subspace U spanned by u,v is invariant under multiplication by v, since v*u=v and v*v=-u. On the one-dimensional quotient D/U this multiplication acts by a scalar lambda in F_3. Thus multiplication by v-lambda*u has image in U and is singular, impossible because v-lambda*u is nonzero. This proves disjointness. The two 13-element sets therefore partition H minus zero.

## 4. The cap cannot contain two regular K-orbits

Every projective short direction outside H has quotient representative in w+D. Normalize its vector representative to have that quotient; this choice is unique among its two signs. Since K acts regularly on quotient chart directions, each K-orbit of normalized short representatives has size 27 and has exactly one representative over w. There are 108 short directions outside H (the four shorts in H are excluded), so there are four such orbits. Take representatives x+h and x+h' over w from distinct orbits, with h,h' in H distinct. For u!=0 let L=k_u-I. Since k_u^3=I, its inverse is I-L+L^2. Also L^2 x=B(u,u). The three normalized vectors k_u(x+h), k_u^(-1)(x+h), x+h' have sum

    B(u,u) + h' - h.

Their quotient representatives are w+u, w-u, w, which are distinct. By part 3, either h-h' or h'-h is a nonzero square. Swapping h and h' if necessary, choose u with B(u,u)=h-h'. The three vectors then sum to zero and give distinct collinear projective short directions. This contradicts the cap. Hence at most one such orbit can occur, rather than four. This excludes |K|=27.

## 5. A maximal group must be nonabelian

If |G|=27, its invariant host H has pointwise stabilizer K of order nine, as the restriction image has order at most three and the pointwise order-27 case was excluded. Suppose G were abelian. Choose a nonzero vector w in W fixed by all G, by the same orbit argument, and lift it to x. For k in K, let h_k=kx-x. For g in G, gx=x+h_g with h_g in H. Commutation and the fact that k fixes H give g h_k=h_k. The restriction image of G on H is cyclic of order three with fixed space of dimension one (the local stabilizer is conjugate to a three-cycle on an oriented basis). Thus the injective evaluation map K -> H has image in a 3-element space, contradicting |K|=9. This proves the claimed nonabelian restriction and the bound on abelian subgroups.

## Exact verification, 2026-12-08 UTC

The proof above uses only incidence counting, elementary linear algebra and finite group actions beyond its pinned mathematical prerequisites. As an independent finite check of the division-tensor fact, the executed Python program enumerates all 27^3=19,683 commutative unital bilinear products in dimension three with identity e0: the only free products are e1*e1, e1*e2 and e2*e2. Testing determinants for one representative of each projective direction identifies 288 division tensors. For each, all 13 squares and their negatives partition the nonzero vectors exactly. Any B in part 3 becomes such a product after the indicated isotope and choice of basis with u=e0; no associativity is required. The finite test also checks all fixed-space divisibility cases and both Jordan types.

    python verify-fixed-host-symmetry.py
    unital symmetric tensors 19683 division tensors 288 square partition verified
    3 survives 1 1
    4 excluded: planes per line
    5 excluded: planes per point
    6 excluded: planes per line
    Jordan block multiplicities (size 1,2,3) [(0, 2, 1), (1, 0, 2)]
    Burnside group order divides 27 (3-part of 2160)

Exit code 0. Verifier source commit 9553908f06f132ca710bdbaaace9f561499c442f; Git blob 7dda9074f5e7b3e1329451f5bf0080f1f1848b49; SHA-256 5e5be9a6a89d0516be769abefb5c6d581a98bcb3901317c71b8eb5a8cfc6bf63. The published source was read back with exact text equality and its Git blob matches the executed local source.

No Lean-kernel check is claimed for this theorem. Neither the two remaining order-three Jordan classes nor the residual nonabelian order-27 group is excluded here. No constructive case reservation is altered.
