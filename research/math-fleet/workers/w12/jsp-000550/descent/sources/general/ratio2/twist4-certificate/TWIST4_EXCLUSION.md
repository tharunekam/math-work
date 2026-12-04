# Coefficient two, root class four

A collision of the five-term interval least common multiples with product ratio two cannot have homogeneous sextic root class 4 in the coordinate ordering of the earlier coefficient-two descent. This removes one of the two root classes 4 and 7 allowed by that descent. Root class 7 contains the overlapping center pair (7,8), and remains a separate arithmetic problem.

Let F(x)=x(x²−1)(x²−4). For positive interval centers x,y satisfying F(y)=2F(x), write t=y/x and z=2(t⁵−2)x²−5(t³−2). The discriminant curve is C given by

    z² = D(t) = 9t⁶+32t⁵−100t³+32t+36.

Set T=9t and let r₁,…,r₆ be the six roots of H(T)=9⁵D(T/9). The previously certified root class 4 is anchored at T₀=−18. The earlier true-direction descent proves that any such point determines a compatible normalized half in each of the fifteen complementary quartic elliptic curves. Its matching mask is one of 0, 655672, 1613868, 3170616, 8404992, 9625876, 10018860, 11043092. The units underlying these 24-bit labels are the fixed columns Vkn in the earlier matching descent. We use these established inputs. [Root and elliptic models](../RATIO_TWO.md) · [Normalized halves](../field36-work/TRUE_DIRECTIONS.md) · [Matching descent](../matching-descent/MATCHING_DESCENT.md) · [Independent finite-mask check](../true-local/FINITE_REVIEW.md)

## A compatible half formula

Write Aᵢ=1/(T₀−rᵢ), Z=T−T₀. There are conjugate hᵢ, from a single root-field element, with 1+ZAᵢ=c hᵢ² for a common rational c. Put Hᵢ=√c hᵢ. On a complementary quartet a,b,c,d use q for the ordinate of the base of its quartic and take w=qHₐHᵦH𝒸H𝒹. For each partition ab|cd, the associated abscissa of nonzero elliptic two-torsion and the root of the cubic evaluated at the point P satisfy

    λ = −q²(AₐAᵦ+A𝒸A𝒹),
    Xᴘ−λ = u₁²,       u₁ = (q/Z)(HₐHᵦ+H𝒸H𝒹).

These follow by expanding Xᴘ=[2q(w+q)+q²ZΣAᵢ]/Z². Permute the four roots to obtain u₂,u₃. The standard cubic halving formula gives XQ=Xᴘ+u₁u₂+u₁u₃+u₂u₃, with a common sign chosen on all three u's if needed for the ordinate. It follows by substituting the square roots into the chord-and-tangent doubling law. The signs just written choose the half which sends the all-ones base of the intersection of two quadrics to the elliptic origin. Indeed each u has leading term 2q/Z and XQ has leading term 16q²/Z² there. Any other half map differs by a constant nonzero two-torsion point. Consequently for that partition,

    XQ−λ = (u₁+u₂)(u₁+u₃)
         = (q/Z)² (Hₐ+H𝒸)(Hₐ+H𝒹)(Hᵦ+H𝒸)(Hᵦ+H𝒹).

Replacing H by h multiplies this last four-factor product by c². Thus its squareclass in the marked-matching field is the elliptic descent coordinate. One tuple of six hᵢ serves all 45 flags.

## The four dyadic places

The dyadic defect valuation of a center is 1 for odd integers, 2 at multiples of four, and 3 for integers equal to two modulo four. The later defect valuation is one greater than the earlier one. In each primitive projective chart write the centers as k(u,v), where (u,v)=(1,t) or (t,1) with t even on the second chart. Enumerate all residues through modulus 256 satisfying the defect condition and

    (v⁵−2u⁵)k⁴−5(v³−2u³)k²+4(v−2u)=0.

The signed ordinate in the chart is 2(v⁵−2u⁵)k²−5(v³−2u³). This gives 128 signed disks, 64 in each chart. The reduction at a zero scale is included. Exhaustiveness follows by extending both residues by either possible next binary digit.

The sextic field at 2 has a single place of absolute ramification degree six. For each disk and each c in {±1,±2,±5,±10}, set V=c(9t−θ)/(T₀−θ) or c(9−tθ)/(T₀−θ) on the reciprocal chart. Replacing c by its inverse represents the same rational squareclass. Write n=v(V) in this field, normalizing the uniformizer to valuation one. Let E be the lower bound on the valuation of a change in V across this disk. The linear polynomial defining V makes this bound explicit in etest. The code checks E>n+12. Thus the local squareclass is constant on the disk, by the square criterion on principal units of depth greater than twice the ramification degree.

For each even n, eroot removes the uniformizer to the nth power. PARI's entire unit group modulo the thirteenth power of the maximal ideal is a 2-group. A unit is a square in that group exactly when the exponent at every listed cyclic generator is even. The program constructs a square root at that modulus from the halved exponents. It verifies its error by exact ideal valuations, then applies Newton iteration and reduces integral-basis coordinates to limit coefficient growth. The last square error d=v(s²−V) is computed again exactly. For any actual V in the disk there is a choice of the square root with root error at least min(d,E)−n/2−6, by Hensel's lemma. Every conjugate has the same bound. The only independent sign in this root field is the global sign, which leaves all four-factor products unchanged.

For the two pairs of a quartet let S,P be the sum and product of the two values s and let S′,P′ be the corresponding quantities for the other pair. The resultant of the two complementary pair polynomials, with the sign reversed on the second pair, is

    (P−P′)²+(S+S′)(SP′+S′P).

Its expansion is precisely the four-edge product above. shared45.gp constructs the ordered quadratic refinements of each flag; edgeprod takes their traces and norms and checks that the result descends to the marked field. Each edge sum has valuation at least n/2, in the sextic uniformizer units. An error in the whole product has absolute 2-adic valuation at least [min(d,E)−n/2−6+3n/2]/6. A place is used only when this strictly exceeds the valuation of the computed product plus two in the same absolute normalization. Its squareclass is then certain. All target squareclasses use full local unit logarithms modulo the (2e+1)th power of the corresponding maximal ideal, together with the valuation parity. The four absolute ramification degrees in the marked field are 24,12,6,3 with residue degree one each.

Every reciprocal disk now has empty mask set. The finite disks with t=0 modulo eight permit only 10018860, and those with t=4 modulo eight permit only 11043092. The two nonbase known rational controls independently give their expected singleton masks, 9625876 at t=−1/2 and 10018860 at t=−16/5. These tests use the same root approximation and resultant.

## The dyadic logarithms

Use s=1/t and W=zs³, so that W²=9+32s−100s³+32s⁵+36s⁶. Use the two differentials ds/W and s ds/W and the four global generators in the accompanying rank note. The change from the original differentials is given by ds/W=−t dt/z and s ds/W=−dt/z. Translate [288]P by the reference degree-two divisor with s=1+2¹⁰ and s=2⁹, taking the two W values congruent to 3 modulo 32. In the Mumford presentation, a degree-two divisor represents its class after subtracting a hyperelliptic fiber. Thus the effective divisor consisting of the curve point and O− represents the point based at O+.

The program checks that the translated divisor has two rational 2-adic roots near the reference, each with displacement d of valuation at least two, and has the same ordinate branch modulo eight. At the reference the equation for (W−3)/2 has a unit partial derivative in this ordinate. The local integrals of these differentials on the two smooth disks sum to log([288]P), by the local identity between the abelian logarithm and integration of invariant differentials under the Abel map. Expand 1/W around each referenced root, integrate through degree 24 and divide the sum by 288. For the Taylor term of degree j in the normalized displacement variable, the bound on its valuation is j v₂(d). In fact every nonconstant coefficient of the sextic is divisible by four, so the coefficient of degree k in the normalized sextic increment has valuation at least 2+k v₂(d). The bound v₂(binomial(−1/2,l))≥−2l proves the claim. The integrated tail after division by 288 has valuation greater than seven. The arithmetic also checks the available coefficient precision. This yields both logarithms modulo 128.

On each allowed finite disk, t=4u and z=2w; the resulting polynomial w²=D(4u)/4 has constant term 9 and every nonconstant coefficient divisible by 32. Its unit square roots and inverses on a fixed branch have integral Taylor coefficients. The mod-256 t disk therefore fixes both logarithms modulo 128 by integrating −t dt/z and −dt/z. On a reciprocal disk s=2u, W²=9 modulo 32 with the same integral expansion, giving at least as much precision. The signed ordinate in each disk selects its branch. The script requires an actual 2-adic lift of every listed signed disk before evaluation.

For a log vector (U,V), the two coordinates 2U and (V−123·2U)/2 of every global generator are 2-adic integers. These linear functionals therefore send the full rational Mordell–Weil group into the integral lattice over the 2-adics, since the four generators have odd index in that group. Their reductions modulo eight may be applied to the coefficients of the generators. The retained disks have enough precision for both functionals. [Rank and mod-two generators](JACOBIAN_RANK.md)

## Finite flags, Jacobians and the empty intersection

At each good prime in the table, the code works in a single finite field containing the sextic roots. It computes Frobenius root orbits. For either rational unit squareclass it requires each root ratio to possess the appropriate square root in its native residue field. It explores all conjugate choices, up to the common sign. A possible zero at a single branch residue is allowed. These tests exhaust the reduction of any global h-tuple: in the primitive projective chart there is a unit root ratio, so the common scalar can be chosen to be a local unit. At infinity the projective numerator of each root ratio is one after a common unit factor.

All marked primes are handled using the maximal order and residue-field embeddings. Each flag is identified by its actual quartet and its actual torsion root λ, evaluated in the common finite field. The per-flag unit character of the four-edge product is evaluated with exponent (pᶠ−1)/2 for the native marked residue degree f. All flags are tested on the same six conjugate choices. At T=T₀ the local expansion replaces an edge sum which vanishes by its leading coefficient hᵢ(Aᵢ−Aⱼ)/2. Opposite signs in a four-cycle occur an even number of times. The discarded power of T−T₀ is a square; specialization of the elliptic Kummer character is thus valid also when the half reduces to infinity or two-torsion. Each of the three known global controls passes throughout the eight-prime computation.

For the signed center point at each prime, the program enumerates all x≠0 modulo p and all y with F(y)=2F(x), retaining (t,z). At projective infinity it includes both signs. When x and y vanish modulo p simultaneous cancellation of their common rational scale forces t=2 and z=−30, by the divided center polynomial. This includes all reduction cases of integral centers. The flag mask and both Jacobian images must agree at one signed point.

The finite Jacobian uses the standard odd hyperelliptic model obtained by moving any branch root to infinity over its finite extension. Cantor arithmetic takes place there, and all inserted classes are images of rational degree-one or conjugate degree-two divisors. Multiplying by the primary cofactor isolates the full 2- or 3-part of the rational group; the polycyclic subgroup enumeration must reach the exact order from the Weil polynomial. Any supplemental quadratic point enumerations are Frobenius traces. The code forms cyclic coordinates with the verified relations, then quotients by eight or three times the *entire* primary group.

At the separate good prime seven the Jacobian has order 143, proving there is no rational three-torsion. The product map on four generator coefficients modulo three has zero kernel on the table primes. As the global rank is four, the four generators span modulo three as well as modulo eight. Each rational point has simultaneous generator coefficients under these two moduli. Its mod-eight tuple has first two entries odd and third entry even by its global root class. Testing these tuples against the dyadic data, then requiring the good-prime pair of images to come from one admissible signed point, gives the following counts.

| Last place applied | Mask 10018860 | Mask 11043092 |
|---|---:|---:|
| Dyadic logarithms and flags | 5184 | 5184 |
| 17 | 1728 | 1728 |
| 53 | 576 | 576 |
| 59 | 192 | 192 |
| 61 | 96 | 96 |
| 127 | 16 | 32 |
| 367 | 8 | 32 |
| 823 | 0 | 8 |
| 853 | 0 | 0 |

Both global possibilities have empty images. Run python3 replay.py --gp /path/to/gp and compare stdout with receipt.json, using PARI/GP 2.17.2 and the earlier field-model sources at their original relative paths. The final proof uses eight ordinary primes, a dyadic group logarithm calculation and the true-to-fake descent rank bound on J. It covers only root class 4 of the coefficient-two case.
