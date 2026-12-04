# Full bases and generic scale rigidity on all pure sextic gaps

Together with pure_sextic.md this completes the integral groups in all four rank-two classes. Together with pure_all_products.md it proves that for every nonzero rational r,s, distinct unordered products of nonzero signed lower-root sections on the gap s(rt⁶+1) are distinct rational functions. In particular there are no generic two distinct positive rows with two parallel column gaps in this same cube class. The statement on specializations is confined to the explicit strips and computations below.

Write f=rt⁶+1, w³=f, D=sf and E_s:Y²=X³−432s². A normalized point (X,Y) on E_s gives the raw short point (w²X,fY) on E_D. Let I_c denote the rational isogeny

    I_c(X,Y)=(X+4c/X², Y(1−8c/X³))

from short coefficient c to −27c. It pulls back the invariant differential dX/(2Y) unchanged, as is immediate by differentiation. All maps below have the same marked deck orientation. The only rational equivariant constant translations on E_s are zero, so equal differentials imply equality of such maps.

## r=−1, s=1/4

The maps F₁,F₂:C→E_s are I₁ applied to (−w,t³) and (w/t²,1/t³). Their differentials are t²dt/w² and −dt/w². They are orthogonal character lines as in pure_sextic.md and have degrees nine each. There is a simpler primitive map H whose raw lower and upper roots are

    ((t²+t−1)/2, (1+t−t²)/2).

Its normalized short coordinates are X=3w/(1−t²), Y=9t/(1−t²). Thus its differential is (1+t²)dt/(3w²), giving 3H=F₁−F₂. Its degree is two. The basis H,F₁ has integral degree form 2a²+6ab+9b². The determinant of twice the associated Gram matrix is 36, so only 2 and 3 could divide the index. For a,b not both even, the norm is nonzero mod 4; thus no half-class is integral. A third-class of integral degree requires 3|a. The only remaining nonzero candidate up to sign is F₁/3, of degree one, impossible from a genus-four curve. This proves full saturation.

## r=432 or −11664, s=2

For r=432 use the normalized odd map F=(12w,864t³) of degree three. For r=−11664 use F=I₆₄(−4w,864t³) of degree nine. In each case the displayed point lies on the claimed model and the raw version scales by w²,f as above. These are odd under t↦−t in the group law. Set β=1/6 in the first case or −1/18 in the second, so β³=s/r. On the quotient B by the involution t↦−t use x=t², so w³=rx³+1. This genus-one curve is isomorphic over Q to E_s by the ordered affine Fermat pair (L,U)=(β/x,βw/x); denote this map by Ψ. The normalized even section is H=[3]Ψ composed with C→B. Indeed σ changes (U,L) to (ωU,L), and simultaneous inverse scaling has the same action on the differential. Their difference is translation by an infinity flex (evaluate at infinity), killed by [3]. It follows that H is equivariant of degree 18. All these assertions are on smooth projective models.

For entirely rational formulas on the raw short model, the first 3-isogeny applied to Ψ has normalized coordinates

    (36β²w/x², 108s(f+1)/(f−1)).

This follows by inserting the Fermat pair into X=12s/(U−L), Y=36s(U+L)/(U−L), applying I_(−432s²) and using w³−1=rx³. Therefore put R=(36β²f/t⁴,108D(f+1)/(f−1)) and c=11664D², compute (Z,W)=I_c(R) and use the raw H=(Z/9,W/27). The two composed normalized 3-isogenies and the final scaling give multiplication by three, with the usual invariant differential normalization.

F and H are orthogonal because of opposite parities under t↦−t. F is primitive: degree three is squarefree, and dividing a degree-nine F by three would give degree one. The only possible divisibility of H is by three. If H=3H′, the rational equivariant map H′ would also be even, since 3(H′(−t)−H′(t))=0 and rational equivariant torsion maps are trivial. It would thus factor through B as an equivariant degree-one map. The preimage of the rational fixed flex of E_s would be a rational fixed point on B. The fixed points of w↦ωw on B have w=0 and rx³=−1, impossible over Q since neither value of r is a cube. In projective coordinates (x:w:z), being fixed with w≠0 would require x=z=0, impossible on the cubic. This proves primitivity of H. The even and odd rational directions thus have primitive generators H,F. Twice any rational section is a sum of one even and one odd section, so the only remaining possible nontrivial index is the half-sum. Its degree (3+18)/4 or (9+18)/4 is not an integer. The full bases F,H consequently have respective matrices diag(3,18), diag(9,18).

The native rational implementation pure_other_bases.py checks both curves and produces explicit positive six-root strips by small basis combinations. For r=−1 and t=2/3 it recovers the previously catalogued strip in structure/scale-cores.tsv. At (r,t)=(432,1/2) it gives (1133637,1225761),(157301,729809),(145863,729315). At (−11664,1/3) it gives (4113823969,3678115249),(2874433677,1572530397),(2708371014,178058994). All numbers are primitive integer roots before cubing. No claim of an unrestricted third column follows.

## All same-class generic products

Use the torsion-locus argument from quartic_all_products.md with genus g=4. The prime seven is split and ordinary on the constant Fermat target E₁ after simultaneous twisting, and an order-seven translation cannot preserve a genus-g′ normalization with 2≤g′≤4. Optimizing the Hodge bound over ample classes h₁F₁+h₂F₂ gives Z²≤2d₁d₂/e²: set h₁/h₂ to make the two terms of H·Z equal, using the two positive coordinate degrees d₁,d₂. Thus the simultaneous torsion count on C is at most 207d₁d₂, and any index in a disjoint-support lower-root product identity has degree strictly below (207d₁d₂+6)π²/18. For r=−1 choose the unimodular pair H,F₁−H with degrees 2 and 5. For the other two classes use the displayed bases with coordinate degrees 3,18 and 9,18.

The finite ellipse test specializes the full *original* bases, checks the two actual points on E_D and all lower roots are defined and nonzero, and sorts the full list of products including squares. When computing H=[3]Ψ one may choose any cubic root of f modulo the split prime, since raw equivariant coordinates are rational. pure_other_products.py reproduces the following; the degree caps round up the proved bounds.

| (r,s) | Degree cap | Nonzero vectors | Distinct products |
|---|---:|---:|---:|
| (−1,1/4) | 1140 | 1188 | 706266 |
| (432,2) | 6150 | 2634 | 3470295 |
| (−11664,2) | 18410 | 4540 | 10308070 |

There are zero collisions in every case. The fourth rank-two model (27,1/4) was proved in pure_all_products.md. In rank one or zero the single-slope primitive flex argument of quartic_all_products.md applies. The rank classification in pure_sextic.md exhausts all pure twists, which completes the assertion.
