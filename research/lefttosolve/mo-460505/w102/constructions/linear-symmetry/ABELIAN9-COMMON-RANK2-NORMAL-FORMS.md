# Common-host order-nine symmetry: four rank-two normal forms

## Scope and conclusions

The remaining order-nine linear stabilizer in the conditional regular F3^7 translation model has one common fixed host and common quotient rank two (ABELIAN9-COMMON-RANK1-EXCLUDED.md, a2621881dafe3b377a1bf0a06fe0c5c50adf646d). This note reduces all its linear representations to four explicit parameter choices, completely excludes one by independent finite cap tests, and constructs genuine complete invariant 112-point projective caps for the other three. These are caps only; the nine-nonshort-direction host partition, defect orientation and 27-point triangle hull geometry are not certified.

## 1. Rank-two normal form

Use the blocks and common kernel K of the earlier commuting-block argument. Now dim K=2 and dim Q/K=2, where Q=V/H. For z,h generating E, the induced maps A_z,A_h:Q/K -> K are invertible. Identify Q/K with K using A_z, and set C=A_h A_z^-1. Each C-jI for j in F3 is invertible because the corresponding nonidentity E element has quotient rank two. Thus C has irreducible quadratic characteristic polynomial. Identify K and Q/K with F=F9=F3[i]/(i^2+1), so C acts by a field scalar outside F3. As the group parameter varies, the induced maps A_a are exactly multiplication by a in F.

The commuting relation L_h A_z=L_z A_h gives L_h=L_z C. Hence the images of L_a for nonzero a are all the same two-dimensional subspace J of H, and L_a is multiplication by a after identifying J with K by L_z. Choose a one-dimensional complement of J in H. In coordinates (u,v,k,t) in F x F3 x F x F, the transformations of E therefore have the form
    (u+a k+B_a(t), v+C_a(t), k+a t, t),
with B_a:F->F and C_a:F->F3 linear in t. Multiplication gives B_(a+b)=B_a+B_b+ab t and C_(a+b)=C_a+C_b. Set beta(a,t)=B_a(t)+a^2 t and gamma(a,t)=C_a(t); these are F3-bilinear in (a,t) because 1+2=0.

Every F3-linear map F->F is uniquely alpha t+delta t^3: the proposed two coefficients give dimension four over F3, and the kernel of this parameterization is zero by evaluating at 1 and i. It follows that beta is uniquely an F-linear combination of a t, a t^3, a^3 t, a^3 t^3. The linear coordinate changes u -> u+M(k) and k -> k+N(t) add M(at)-aN(t) to beta, where M,N are F3-linear. Writing them in the above form shows that these shears can kill all terms except b a^3 t. For gamma, the nondegenerate trace pairing on F gives the unique form Tr(c a t+d a^3 t): any functional in t is a trace pairing, and its coefficient is F3-linear in a. The shear v -> v+Tr(e k) eliminates c. Thus the group is equivalent to
    T_a(u,v,k,t)=(u+a k-a^2 t+b a^3 t, v+Tr(d a^3 t), k+a t, t),
for b,d in F. Direct multiplication also verifies T_a T_a'=T_(a+a').

Scale k by lambda, t by mu, u by lambda^2/mu, leaving v unchanged, and relabel a by lambda/mu times a. The new parameters are b'=b mu/lambda and d'=d mu^2/lambda^3. Choose the ratio mu/lambda to make b'=1 when b is nonzero (otherwise take ratio 1), then choose lambda to make d'=1 when d is nonzero. These are invertible coordinate changes and exhaust all groups by four cases b,d in {0,1}. No assertion that these four cases are pairwise inequivalent is required.

## 2. Necessary cap domain

The square of T_a-I sends (u,v,k,t) to (a^2 t,0,0,0). Therefore all 108 short directions outside H have t != 0, since otherwise a nonidentity orbit would be collinear. Normalize a representative using the first nonzero F3 coordinate of t. There are four possible t directions, represented in F ternary encoding by 1,3,4,7, and for each there are 243 normalized points. The subgroup has 108 orbits of size nine on these 972 points, represented uniquely by k=0 and arbitrary u,v. A required invariant 112-cap consists of four shorts in H plus twelve of these orbits.

## 3. Excluded case b=1,d=0

In this case simultaneous scaling of u,k,t by the same nonzero field element preserves the group and acts transitively on the four t directions. Arbitrary linear shifts u -> u+U(t), v -> v+V(t), where U,V are F3-linear, also commute with the group. Hence any twelve-orbit exterior cap may be normalized to contain the orbit represented by u=v=k=0,t=1. We ignore the four H shorts entirely in this test, so the normalization need only preserve projective collinearity, not the unknown geometric lines.

For every pair of distinct exterior projective points p,q, compute the directions of p+q and p-q. If either lies in the exterior domain, its orbit label together with those of p,q gives a forbidden multiset. All singleton, pair and triple restrictions obtained this way are necessary and sufficient for an exterior union to be a cap.

The published JavaScript verifier constructs physical orbits by explicit T_a, all pair-based forbidden multiset permutations, and a bitset enumeration of candidate sets of size twelve containing the normalized root. It obtains 108 individual admissible orbits, 5562 compatible pairs and no twelve-set; the full reached-node count is 2849989. Its only size pruning is the current selection size plus available candidates being less than twelve. Output:
    {"points":972,"orbits":108,"singles":108,"pairs":5562,"root":0,"exists":false,"counts":[0,1,93,3654,66249,490950,1238292,971541,79209,0,0,0,0],"total":2849989}
Source abelian9_common_rank2_b1d0.js at 25e845fb6fa01af8ed401f49158f6d0ea1558bc4, blob 0d786c49cf1df33d1ec0d40115900c68d690b86f, read back exactly. The independent local Python implementation constructs orbits from k=0 representatives with NumPy field-coordinate arithmetic and tests all four t-normalized roots without using simultaneous scaling. It independently obtains 108 singles, 5562 pairs and no twelve-set for any root. No deferred cases occur.

## 4. Positive cap-only evidence for the three remaining cases

A bare cap test alone cannot eliminate the other three cases. The following explicit 112-point complete projective caps were found and checked independently. Encode F9 coefficients by real+3*imaginary (i^2=-1) and V coordinates by u+9v+27k+243t. Label an exterior orbit by 27j+3u+v for its k=0 representative, where t=(1,3,4,7)[j]. The H entries below are full vector encodings.
    (b,d)=(0,0): H=(1,3,10,12); exterior labels=(0,1,12,13,27,28,42,43,63,64,84,85)
    (b,d)=(0,1): H=(1,3,10,12); exterior labels=(0,1,12,13,27,28,42,43,63,64,84,85)
    (b,d)=(1,1): H=(1,3,9,13); exterior labels=(0,4,10,14,27,31,38,39,55,59,92,93)
Expand each label by all nine T_a and normalize to first nonzero vector coordinate 1. Each resulting 112-point set is invariant under every T_a, contains no collinear triple, and its secants cover exactly the other 981 projective directions. Thus all three are complete caps in PG(6,3). Independent Python and JavaScript directly check every physical point pair and both remaining directions on its line; the JS also explicitly checks invariance under all group elements. Source rank2_cap_witnesses.js at bf9d019a74885a0e2066649a7e3d9663c530f135, blob 900b59a6bbf05db17cc3ddbbb37498464fc5dac2, exact read-back.

These are not geometric witnesses. A next test on these caps is the equivariant partition of the 981 nonshort directions into 109 vector hosts, each with a compatible four-short quadrangle and oriented long support lines. H is fixed pointwise. No other host can be E-invariant, since the local restriction has image of order at most three and its nontrivial kernel would fix that host pointwise. A host stabilized by just a cyclic order-three subgroup may instead have a nontrivial local cyclic action; such size-three host orbits require further analysis and are not excluded by this note. No claim is made that these caps exhaust their classes.

No hosted case ranges changed. These finite obstructions and exact positive cap examples do not solve MO 460505, and are not Lean acceptance or a root submission.
