# Affine functions involving the split companion root

Keep v=b, k, Z, P, Q and c from polynomial-section-theorem.md. In Q(v) let r be a root of

r²+A(v)r+B(v)=0,

where A(v)=(k²−2k−1)v+k²−1 and B(v)=k²v²+(k²−1)v−2k−2. The two roots are the companion inputs in the split-cubic construction. The conic is smooth: the discriminant Δ=A²−4B has discriminant 128k(k−1)(k+1)² as a quadratic in v and nonzero leading coefficient (k−1)(k+1)(k²−4k−1).

**Theorem (computer-assisted).** Fix any rational 0<|k|<1. If R=αv+βr+γ with rational coefficients and β≠0 has (1+R)(1+vR)(1+cR) square in Q(v,r), then R is r or −A(v)−r. Thus an additional conjugate pair of this affine form cannot augment the four inputs of the split construction.

The condition β≠0 matters. Base-field polynomial x can alternatively obey F(x)=Δg² and then acquire a square root over this conic. The separate fixed-k test below covers that possibility for the five-point family.

## Two poles

The affine function R has poles only at the two infinity points of the smooth conic, each of order at most one. First suppose both are poles. The three factors of F(R) have respective pole orders 1,2,3 at each infinity. Their finite odd zeros must pair up. Possible collision sites for factors (1,2), (1,3), (2,3) project to v=1, v∈{0,Z}, and v∈{P,Q} respectively. At most one point can be selected above each v, because R depends nontrivially on r. Such a point has rational r: the collision fixes R to a rational value. The finite odd-zero counts of the three factors are even.

If the middle factor has odd zeros, they therefore lie above a pair IP, IQ or PQ (I=1). The two points of the conic above 1 have r=−1,−2k²+2k+3; above Z they have r=−1,−3−2/k; above P they have r=−k²,(2k+1)/k². Above Q the discriminant is 16Q. To use Q, set Q=q² with rational q>0, q≠1 and k=(q²−1)/(q²+1), and take either r value obtained from the quadratic formula.

For IP and IQ, the finite odd zeros of the first factor must be the chosen point over 1 and a point over 0 or Z. When the latter is Z, the three prescribed values of R determine its affine expression. The conic parametrization by z=(r+1)/(v−1), based at (1,−1), expresses v,r as Nᵥ/D,Nᵣ/D with D=z²+(k²−2k−1)z+k². Let N=DR and N꜀=D²c. The middle numerator D²+NᵥN has two prescribed odd zeros; removing them leaves a scalar times a quadratic square. Its quadratic discriminant must vanish. Likewise D³+N꜀N has two prescribed odd zeros; the residual quartic must be a scalar multiple of a square. Exact polynomial gcds over the single parameter give only r and its conjugate for IP, and no solutions for IQ. All 16 branch choices are in conic-universal-lines.json and conic-Q-lines.json. The possibility that z=∞ is one prescribed zero is accounted for in the homogeneous degree.

For the other middle-factor pairs, prescribe R=−1/v at the two chosen sites v₁,v₂. Let L(v) interpolate their r coordinates. Then R=(v−v₁−v₂)/(v₁v₂)+β(r−L(v)). The same middle quadratic discriminant gives a polynomial in β. Write R=a(v)+βr, so N₁=Norm(1+R)=(1+a)²−A(1+a)β+Bβ². For IP or IQ's remaining subcase impose N₁(0)=0. For PQ impose either N₁(0)=N₁(Z)=0, or discriminant(N₁)=0 when the first factor has a double zero. Eliminate β by resultant and retain any rational roots of the removed polynomial content. Every remaining IP,IQ,PQ case has no admissible parameter. The three conic-pair-*.json files record exact resultants.

If the middle factor has no odd zeros, it is a scalar times a square on the conic: its divisor is even, the conic has a rational point and genus zero, and the square root up to scalar has at most simple poles at the two infinities. It is therefore represented by an affine form in v,r. This form must have nonzero r coefficient; rescale that coefficient to one. Setting D₀=A(0)²−4B(0)≠0 and j=A(0)/2, restriction at v=0 and comparison of coefficients gives

1+vR=4(r+qv+j)²/D₀

for q rational. In fact comparison at v=0 of the constant terms in the basis 1,r gives j and the scalar independently. The first factor must either have its odd zeros above 0,Z, or be tangent (have no odd zeros). In the first case the norms N₁(0),N₁(Z) both vanish; their resultant in q has no allowed rational k. In the tangent case, after removing the vertical factor β² from discriminant(N₁), one gets a quartic T(q,k). The third factor also has no odd finite zeros. Its norm must be a scalar times a cubic square. Reduce the last three coefficient residuals from fitting a cubic square to that sextic modulo T. The three resultants in q have gcd proportional to

k⁵⁶(k−2)⁴(k−1)⁴²(k+1)³⁶(k²−4k−1)¹⁰(k³−k²−k+9)¹².

This has no allowed rational root. Exact data are in conic-tangent-result.json and conic-bsquare-twozero.json.

## One pole

If R has only one pole, let its regular infinity point have slope ρ, satisfying ρ²+A₁ρ+B₂=0, where subscripts denote polynomial coefficients. Since β≠0 the cancellation of its v term forces ρ rational. Put w=2ρ+A₁, j=−(A₀ρ+B₁)/w and l=−(j²+A₀j+B₀)/w. The expansion r=ρv+j+l/v+O(v⁻²) has l≠0, since l=0 would put an entire line in the conic. Set H=r−ρv−j. Then H has a simple zero at this infinity and its only pole is the other infinity.

Writing the finite limit of R as R₀, the case R₀≠0,−1 gives total pole order three for F(R) at the regular infinity and is impossible. If R₀=0 then its zero is simple; the third factor has a simple pole and the middle factor must vanish. Thus R=−H/l by the leading term. The first factor has a unique finite zero, necessarily over 1,0 or Z; test Norm(1+R) at those sites. Its resultant against the slope equation gives no admissible k in all three cases.

If R₀=−1, write R=−1+λH. The first factor has no finite zero, while the middle factor has finite zero divisor of odd degree three. Exactly one odd zero must be over P or Q. Choosing either point there fixes λ=(1−1/v)/H at that point. The cubic Norm(1+vR), divided by its odd factor v−P or v−Q, is a scalar times a square. Eliminate ρ between its quadratic discriminant and the slope equation. All four resultants have no admissible parameter. The three conic-onepole-*.json files record these seven computations.

## Fixed five-family twist

For k=1/2, Δ is irreducible over Q. When F(x)=Δg², the two roots of Δ are both odd roots of exactly one factor of F. They are distinct from 0,1,Z,P,Q. Append monic Δ to one of the labels A,B,C of polynomial-section-theorem.md. In the degree-bound proof include the two roots of Δ in the exceptional set; it then has size at most ten, giving d≤32 by the same Riemann–Hurwitz argument. For odd d≥3 the identical linear Padé equations apply to these enlarged labels. A full-rank minor modulo the prime 1000003 implies full rank over Q; any rank loss is checked over Q and any reconstructed candidate tested in the original polynomial identity. For d=1 compare the degree-two factor directly (or impose its discriminant zero). Across all 364 feasible labeled cases the exact test found no solutions. See conic_twist_fixed.py and twist-1_2.json. This proves that allowing the companion-conic field introduces no new polynomial x in Q[v] on the Sadowski five-family. Higher-degree expressions involving r and individual integral specializations remain possible.
