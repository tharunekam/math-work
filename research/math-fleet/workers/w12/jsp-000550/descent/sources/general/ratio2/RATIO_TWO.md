# Length five, product ratio two: two explicit elliptic curves

Let F(x)=x(x²−1)(x²−4) and let x,y be the two positive interval centers. A collision with product ratio two satisfies F(y)=2F(x). Its direction t=y/x belongs to the genus-two discriminant curve with z²=D(t)=9t⁶+32t⁵−100t³+32t+36. Use T=9t and the monic sextic h(T)=9⁵D(T/9).

## A finite list from the sextic field

For primitive v,w with T=v/w and homogeneous h(v,w) square, put α=v−wθ in N=Q(θ) for a branch root θ of h. Write S₀={2,3,5,509}. At any ℓ outside S₀ the branch polynomial has good separable reduction. If ℓ divides w then α is a unit at every prime above ℓ. Otherwise an ideal above ℓ dividing α has θ reducing to the single scalar v/w. At most one ideal can do so and it has residue degree one. The rational norm is the homogeneous sextic value, hence a square, so this ideal occurs with even valuation. Thus α belongs to N(S,2), the global squareclasses unramified away from primes above S₀.

The field N has reduced polynomial X⁶+10X⁴−10X³+4X+10, discriminant −407200000 and signature (0,3). PARI's full bnfcertify passes, and the ordinary class number is one. There are ten finite S-primes, so N(S,2) has dimension thirteen. The norm-to-Q squareclass matrix has rank four. The five rational S-squareclasses −1,2,3,5,509 inject into N, because a sextic root field with Galois closure S₆ has no quadratic subfield. Their norms are squares.

For a selected unordered pair of branch roots θ₁,θ₂, let K be its degree-15 field, and write Q(T)=(T−θ₁)(T−θ₂), V(T)=h(T)/Q(T). The corresponding degree-30 ordered-pair field is quadratic over K, and the norm to K of v−wθ₁ is w²Q(T). A rational multiplier on the root factor contributes a square under this map. Consequently the twist class of Q(T), equivalently of V(T), comes from at most 13−4−5=4 independent bits, giving sixteen classes. This arithmetic uses homogeneous root evaluation. The finite list for even-degree pair factors does not require any class-group computation in the degree-15 field.

In the basis specified by classes.gp the four quotient generators have root-field S-unit masks 6,10,18,192. An index 0–15 denotes coordinates on these four generators. An independent residue-character check also distinguishes all sixteen pair-norm images.

## Local collision restrictions

At 2 the five-term product defect (product divided by the LCM) has valuation 1 at odd centers, 2 at centers 0 modulo 4, and 3 at centers 2 modulo 4. At 3 the defect has valuation 1 at centers nonzero modulo 3 and 0 at centers zero modulo 3. Thus a ratio-two collision requires the later dyadic defect valuation to be one greater, and the ternary defect valuations to agree.

Projectivize the center pair into either (1,t) or (t,1) with the latter coordinate t divisible by ℓ. A common scale g recovers the integral centers. For the projective coordinates (u,v) the necessary product condition modulo ℓʰ is

    (v⁵−2u⁵)g⁴ − 5(v³−2u³)g² + 4(v−2u) = 0.

The actual common scale is nonzero over the rationals, so division by g to derive this formula is valid. The search retains all residues of g, including zero. It tests the defect conditions where relevant on (gu,gv).

On each admitted projective disk compare the candidate global representative to 9v−uθ at the primes of N above ℓ, allowing a common multiplier from the full rational local squareclass group. The odd-characteristic data are the valuation parity and the unit square character. At 2 the unit part is tested modulo each prime to power 2e+1 using Hensel's lemma. A prime component where the evaluation precision does not determine its squareclass is left free. Thus each discarded candidate is rigorously impossible at the specified place.

| Place | Tested modulus | Allowed indices |
|---|---:|---|
| 2 | 128 | 0,3,4,7 |
| 3 | 81 | 4,7,8,12 |

The joint list is **4 and 7**, with thirteen-dimensional root-field masks 18 and 30 respectively. The tests at 5 and 509 and the additional good primes through 101 retain these two. At index 4, plane-grid slopes −2 and −1/2 realize the global root class. Index 7 has grid slopes 2 and 1/2, and includes the genuine overlapping solution t=8/7. The independent local replay in ../../search2/ratio2-review uses the original elliptic existence condition at both primes.

## Pair field and elliptic equations

The reduced degree-15 field K has discriminant 10739674329760000000000000000 and signature (3,6). The shared branch factors Q,V are obtained by factoring h over K into its unique monic quadratic and monic quartic. For index 4 take T₀=−18. For index 7 take T₀=18. Set δ=Q(T₀), and expand

    V(T₀+z)/δ = az⁴+bz³+cz²+dz+q²,

choosing q=√h(T₀)/δ in K. Both signs of the exhibited controls are points of this quartic. The elliptic model is

    Y² = X³+cX²+(bd−4q²a)X + q²b²+ad²−4q²ac.

For w²=V(T)/δ, z=T−T₀ nonzero, the map and generic inverse are

    X = [2q(w+q)+dz]/z²,
    Y = [(X²−4q²a)z−dX−2q²b]/(2q),
    T = T₀ + (2qY+dX+2q²b)/(X²−4q²a).

The inverse requires a separate check on its exceptional fibers. pair.gp verifies the equations, both signs of the nonbase controls, and their inverse slopes. Both j-invariants have degree fifteen. The remaining arithmetic task is to bound the rational-coordinate fibers relevant to disjoint positive integral centers on **both** curves.

## Common degree-45 two-torsion field

For the four roots of V, a nonzero two-torsion class is a partition into two pairs. The stabilizer in S₆ of the distinguished first pair of branch roots together with a pairing of the remaining four is a Sylow two-subgroup of order sixteen. Thus the cubic two-torsion extension of K has degree 45 over Q, with signature (9,18). The explicit polynomial and embeddings are recorded by shared45.gp. Its discriminant is 2⁶⁴·5⁵⁰·509¹⁸, with relative discriminant norm 2⁴·5²·509⁶ over K. The script proves that the roots in the absolute model satisfy the actual elliptic two-torsion cubic for each twist.

The permutation-lattice computation norm_relations.py gives eight compositions of integral Galois-equivariant transfers whose sum is the identity modulo two. The intermediate fields have degrees 1,6,6,15,15,36. The two small sixes are the ordinary and outer sextic fields, the two fifteens the pair and matching fields, and the degree-36 field their inner–outer sextic compositum. On squareclasses the transfers compose to the identity exactly, because an integral endomorphism I+2B sends a field element to itself multiplied by a square. Restriction, conjugation and norm preserve the condition of even valuations away from S. Obtaining complete S-squareclass groups for these smaller auxiliary fields would therefore generate the required degree-45 candidates. The outer resolvents are certified against finite-field polynomial factorizations by Chinese remaindering with an explicit coefficient bound in outer_fields.gp. This norm relation supplies no rank bound on its own.

The independently checked elliptic control points give lower rank bounds three and five at indices 4 and 7. A separate 701-adic calculation on those generated subgroups is conditional on a global closure bound. Matching unconditional rank upper bounds have not been obtained. Thus this reduction does not settle the ratio-two case.

## Reproduction

Run GP 2.17.2 under the settings of the 4/3 manifest in the parent directory.

    gp -q -s 512M classes.gp local.gp controls.gp
    gp -q -s 512M classes.gp pair.gp shared45.gp
    gp -q -s 512M classes.gp pair.gp outer_fields.gp
    python3 norm_relations.py

The subgroup inventory and ordinary BNF probes are separate feasibility computations. Timing stamps in the shared-field receipt are informational. Independent ratio-two local and transfer verifiers are in ../../search2/ratio2-review and ../../search2/ratio2-rank-review.
