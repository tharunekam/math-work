# Exclusion of the remaining order-27 linear symmetry group

**Theorem.** For a hypothetical regular ternary translation model of MO 460505 on F_3^7 with 27-point planes, the linear automorphism group has order at most nine. In particular it is elementary abelian. This strengthens FIXED-HOST-SYMMETRY-BOUND.md (82356e0fb8d1ed963b4b053f14c9c38febde2c4c), which left a nonabelian exponent-three group of order 27. The argument eliminates that entire group class, not just a chosen matrix representation or the Bose catalogue.

## 1. Central commutator and its Jordan form

Suppose |G|=27. The previous theorem gives an invariant host H, pointwise stabilizer K of order nine, and a nonabelian group G of exponent three. Its center has order three (a larger center would make the quotient cyclic, hence G abelian); the quotient by the center is abelian because it has order nine. Thus the nontrivial commutator subgroup equals the center. K is normal of index three and contains the center, since otherwise K together with the center would generate an abelian G. Choose g outside K and y in K with nonidentity commutator z=g y g^{-1} y^{-1}. Then K=<z,y>, and z is central.

All nonidentity elements fix exactly a three-dimensional vector host and have Jordan blocks either (3,3,1) or (3,2,2). In particular ker(z-I)=H. Put t=z-I. If z has blocks (3,3,1), view V as R3^2 plus R1, where Ri=F_3[t]/(t^i). Every group element commutes with z and hence is R3-linear. Taking the R3^2-to-R3^2 diagonal block modulo t^2 is a ring homomorphism into M2(R2): in a product, the extra summand factoring through R1 has image in t^2 R3^2, so vanishes modulo t^2. Consequently taking its determinant defines a group homomorphism into the abelian group R2^*. But z maps to (1+t)I_2, of determinant 1+2t != 1, contradicting that z is a commutator.

Thus z has blocks (3,2,2). On W=V/H of dimension four, the induced t has rank one and kernel D of dimension three. The map t:D -> H defined by applying t to any lift is well defined, injective, hence an isomorphism; denote it by h. It intertwines the actions of G because z is central. Every element of K fixes H pointwise, hence fixes D pointwise in W. The action of K on W is faithful by the earlier square-zero obstruction. All elements of G act trivially on W/D, since it is one-dimensional and the group has exponent three.

## 2. A forced field action, without choosing a representation

Choose w in W outside D. For k in K let u(k)=(k-I)w in D. The map u is additive (K fixes D) and injective (if k also fixes w, it fixes all W). Its image E is two-dimensional. For a in G, normality of K and the fact that a^{-1}w-w lies in D show u(a k a^{-1})=a u(k). The restriction of g to H is a single size-three Jordan block with eigenvalue one by the local host stabilizer theorem. Via h the same is true on D. Thus E is its unique invariant two-dimensional subspace, namely ker((g-I)^2|_D)=im((g-I)|_D). Since (g-I)^3=0 on W, (g-I)w belongs to E. Multiplying g on the left by an element of K therefore makes it fix w. This replacement preserves g y g^{-1}=yz, since K is abelian, and preserves its restriction to H and D. Use this new g henceforth.

A lift x of w can be chosen fixed by g: on the affine fibre over w its action is x+b on a chosen origin x, with b in H; g^3=1 gives (g-I)^2 b=0. On H the latter kernel equals the image of g-I, so an origin shift in H makes b zero.

For k in K define B_k:D -> D by B_k(d)=h^{-1}((k-I)dtilde), where dtilde is any lift to V. This is well defined because k fixes H and D. The map k -> B_k is additive because (k-I) maps the inverse image of D into H and annihilates H. Also B_z=I by the definition of h. Each B_k for nonidentity k is invertible: if (k-I)dtilde=0 then dtilde is in the fixed host H, so d=0. Set M=B_y. Thus M has no eigenvalue in F_3 (each M-lambda I is invertible), and its cubic characteristic polynomial is irreducible. The commuting operators y-I and z-I applied to x give B_y(u(z))=B_z(u(y))=u(y). Identify D with the field F_3[theta] of order 27 by letting multiplication by theta be M and the vector u(z) be the unit 1. This identification exists since the minimal polynomial of M is irreducible cubic and u(z)!=0. It identifies u(y) with theta, E with span(1,theta), and B_k with multiplication by u(k) for every k in K.

Conjugating B_y by g (using h equivariant) gives M+I. Moreover g fixes u(z), since z is central and g fixes w. Thus g acts on D as the field automorphism sigma: theta -> theta+1. Its action on H via h is the same. The three roots of the minimal polynomial of theta are theta, theta+1, theta+2, so this polynomial is X^3-X-c for c=1 or 2 in F_3. (c=0 is reducible.) Both fields are retained in the finite check.

## 3. Normalizing the chart action

Every short direction outside H projects to W outside D. Indeed if it projected into D, its representative v would satisfy k v=v+b for nonidentity k in K and nonzero b in H (fixed-space property); k^2 v=v+2b, giving three distinct collinear short directions. Thus all 108 shorts outside H have unique vector representatives with quotient in w+D, the affine chart of PG(W) determined by w.

Choose a g-equivariant linear lift s:D -> V of the quotient map over D. To see existence, take a cyclic vector d0 for g on D. The vectors d0,g d0,g^2 d0 form a basis (since g has a single size-three Jordan block). Lift d0 arbitrarily and send the other two basis vectors to its corresponding translates; g^3=1 gives equivariance.

Write k_u for the element corresponding to u in E and k_u x=x+s(u)+h(q(u)). Then k_u s(d)=s(d)+h(ud) by the formula for B_k. The group law gives q(u+v)=q(u)+q(v)+uv. Also q is sigma-equivariant by the conjugation action, equivariance of s and h, and g x=x. It follows that ell(u)=q(u)-2u^2 is an additive, sigma-equivariant map E -> D, since 4=1 in F_3. We may absorb ell into the section: every such map extends equivariantly to D. Explicitly with L=sigma-I and cyclic d0 having L^2 d0!=0, E has basis Ld0,L^2 d0. The vector ell(Ld0) belongs to ker L^2=im L; choose b with Lb=ell(Ld0), and extend ell by mapping d0,Ld0,L^2d0 to b,Lb,L^2b, respectively. Replace s by s+h composed with this extension (that is, add h(ell_ext(d)) to s(d)). Then q(u)=2u^2.

In these coordinates every chart representative is uniquely

    x+s(d)+h(r+2d^2),  d,r in F_27.

The K action translates d by u in E while fixing r, because 2(d+u)^2=2d^2+du+2u^2. The action of g sends (d,r) to (sigma(d),sigma(r)). In particular K has nine-element regular orbits in the chart, indexed by the coset j=d+E and r. There are three cosets j (identified by the theta^2 coefficient). Since sigma acts trivially on D/E, the shorts in this chart are determined by three sigma-invariant offset sets A_j in F_27. Their sizes satisfy

    |A_0|+|A_1|+|A_2| = 108/9 = 12.

The four short directions Q in H, transported to D by h, are a sigma-invariant projective quadrangle containing <1>, the unique fixed projective direction of sigma (the number of fixed points on Q is 4 modulo 3).

## 4. Exact necessary cap conditions

For each j the following conditions hold:

- If r,r' are distinct in A_j, their difference direction does not belong to Q. Otherwise two chart representatives with the same d and this direction in H would be three collinear shorts.
- No three distinct r,r',r'' in A_j sum to zero, because three chart representatives with the same d would then be collinear.
- For every nonzero a in E, no sum of three members of A_j, allowing repetitions, equals -a^2. Indeed the three chart representatives with d,d+a,d-a respectively have vector sum h(r+r'+r''+a^2); their quotient representatives are distinct, so zero sum contradicts the cap.

For every a outside E the same argument with d,d+a,d-a uses all three distinct cosets; therefore

    (A_0+A_1+A_2) intersect {-a^2 : a outside E} = empty.

These are necessary conditions only; dropping all other cap and incidence requirements cannot eliminate a valid witness. The conditions suffice for the following contradiction.

## 5. Exhaustive independent finite check

Use coefficient triples of 1,theta,theta^2 and sigma(a,b,d)=(a+b+d,b+2d,d). Enumerate all four-subsets of the 13 projective points in H, retaining only sigma-invariant caps containing <1>; exactly three result. The action of sigma on the 27 vectors has 11 orbits (three singletons and eight triples). Enumerate all 2^11=2048 unions for each Q and each c in {1,2}, testing the three within-coset conditions. The first square set {-a^2:a in E minus zero} has cardinality four; the exterior square set has cardinality nine. All admissible A have size at most four. Their full size histograms (sizes 0 through 4) are:

    Q class 1: 1,3,0,3,6
    Q class 2: 1,3,0,3,3
    Q class 3: 1,3,0,3,3

The result is the same for both c. Since the three sizes must sum to 12, each must be four. Test all ordered triples of admissible four-sets for the last cross-coset condition, exactly 6^3+3^3+3^3=270 per field. None passes in either field.

The two executed verifiers generate the field data and cap sets independently: Python uses tuple polynomials and direct modular reduction; JavaScript uses integer-encoded coefficients, an explicit square formula and a full orbit-union histogram. Both produce the same counts. The JavaScript verifier independently asserts the maxima and the absence of any surviving triple. Its three Q classes in integer encoding a+3b+9d have representatives [1,9,13,16], [1,10,14,17], [1,11,12,15]. Both commands exited zero:

    python verify-order27-cap.py
    node verify-order27-cap.mjs

Python source commit b910b59923016634beff731357846c7391fda43e, blob 3454d96e6040bea8174274c6a717c5e5df1290e6, SHA256 33ac358ba4dc603b3c1885bb473f8c2550533349ed5df637b4169de61f7074c3.
JavaScript source commit b5768886e51e0c5e9bfa7e97ae8cf02b15c3c3ff, blob cd064f77d6f42c1c676ed6c2da1d62bb80b4c39f, SHA256 9b5fab9625440ac1de72bf9ca5e68db3cb1a9bbf7a6760bc7fd782467e03a3fd.
Both published blobs match the executed local bytes.

This excludes G of order 27. As its order divides 27 and its exponent divides three, G has order 1, 3 or 9, and is elementary abelian. No assumption about Bose embeddings was used. This does not exclude all groups of order nine, nor does it exclude the regular translation family without extra linear symmetry. No Lean-kernel verdict or unrestricted proof is claimed. No constructive reservation is changed.
