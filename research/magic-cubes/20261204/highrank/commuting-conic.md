# Two commuting quadratic projections have exact rank two

Let k be a finite rational parameter other than 0 and 1. On the smooth projective conic
$$
 u^2=1-k^3+k^3 t^2
$$
put v=(1+t)/2 and D=v(1-v). Its rational point (1,1) identifies the function field with Q(s). The curve E'_D defined by Y²=X³+16D² has free rank exactly two over this field. The pivot and the section with normalized ordinate (1+u)/2 form a basis modulo torsion. In particular, arbitrary section degree gives no third independent direction. This statement concerns rational functions on the conic. Its rational-point specializations may have larger rank.

This theorem covers every quadratic weight with six distinct branch points that admits two independent rational degree-two section maps with commuting involutions (one may take the pivot for one of the maps). Indeed the induced involutions on the base P¹ are distinct and act freely on the six branch points. For every degree-two section ordinate b, the cube relation b(1-b)/D forces the six branch points into the fibers over 0,1,∞, so each fiber consists of two simple points. The fiber pairs are the involution matchings, with each pair individually rational as a divisor. If two maps had the same involution they would factor through the same degree-two elliptic quotient, giving dependence since End_Q(E₀)=Z. A chosen pair not containing the original pivot can be recentered on its first ordinate by the cube-class twist isomorphism. Their joint action on the set is faithful, since an automorphism of P¹ fixing three points is trivial. If two such involutions commute, their Klein four group has orbits of sizes two or four, with at least one common paired edge. Matchings which agree on all six give the same involution, so there is exactly one common pair and one four-point orbit. Permute the branch values 0,1,∞ separately for each map to send this pair to the pole divisor. These permutations preserve the cube class of b(1-b), as is seen on the generators b↦1-b and b↦1/b. Both relabeled ordinates now have the same two simple poles, and the product of their two complementary factors vanishes at the remaining four points simply. Hence their ratio w(1-w)/(v(1-v)) is a constant and is a cube in Q(s). Its cube root lies in Q. Writing it k³ gives the stated equations after t=2v-1 and u=2w-1. They give the full original function field because the two degree-two subfields are different and the degree of Q(s)/Q(v) is two. The relabeling may change the model of E'_D by a rational twist isomorphism: scaling D by a cube gives an isomorphic curve. No ramified base change is used.

## The two visible elliptic factors

On the smooth projective cover H with z³=D, the maps to E₀ given by y²=x³+16 are
$$
        (x,y)=(-4z,4t),\quad (-4kz,4u).
$$
They both have degree two. The function field of H is the compositum over Q(z) of the two double covers
$$
             t^2=1-4z^3,\qquad u^2=1-4k^3 z^3.
$$
The two triples of finite roots are disjoint because k³≠1. The independent sign changes have rational quotients E₀, E₀ and C, where
$$
        C:\quad V^2=(1-4z^3)(1-4k^3z^3).
$$
The third map sends (z,t,u) to (z,tu). The smooth projective C has genus two since its right-hand side is a separable sextic. The full quotient is the z-line. The three nontrivial characters of the Klein four group decompose the Jacobian up to Q-isogeny into E₀² × J(C). One can see this directly by pulling back the forms from the three quotients, with nontrivial distinct characters and dimensions 1,1,2. The smooth projective H has genus four because the degree-four map to the z-line has seven branch values (six finite and infinity) of inertia two, giving genus four.

A section over Q(s) gives a Q-map H→E₀ by (x,y)=(X/z²,Y/z³); it commutes with deck rotation on the source and (x,y)↦(ωx,y) on the target over Q(ω). Translation constants fixed by this rotation are the three rational flexes. Modulo this torsion, sections inject into Hom_Q(J(H),E₀); over Q the endomorphism ring of E₀ is Z. The two maps displayed above induce independent homomorphisms by their sign characters. Thus ruling out Hom_Q(J(C),E₀) proves rank exactly two.

## The CM test

Over an algebraic closure rescale the variables in C to write y²=x⁶+c x³+1 with
$$
 c^2=(1+q)^2/q,\qquad q=k^3 .
$$
This model is smooth, as c²≠4. The two involutions (x,y)↦(1/x, ±y/x³) have elliptic quotients with equations
$$
             W^2=(X\pm2)(X^3-3X+c).
$$
For instance take X=x+1/x and W=y(x±1)/x². The two involutions differ by the hyperelliptic involution, and the induced elliptic factors decompose J(C) up to geometric isogeny. The factors are isogenous to each other. Otherwise their two isotypic factors would each be preserved by every geometric automorphism of J(C). The first reciprocal involution acts as +1 and -1 on these factors, so it would commute with the order-three automorphism R:(x,y)↦(ωx,y). In fact it conjugates R to R⁻¹. The induced action of R on the Jacobian has order three, as witnessed by dx/y, yielding a contradiction. In particular, if a geometric factor is isogenous to E₀, both elliptic quotient j-invariants must be algebraic integers by the integrality of CM singular moduli.

For a binary quartic with coefficients a,b,d,e,f the invariant I is 12af-3be+d², and j=256 I³/discriminant. Applying this to the two quartics gives
$$
 I_\pm=45\pm18c,\qquad
 j_\pm=\frac{6912(5\pm2c)^3}{(4-c^2)(c\mp2)^2}.
$$
The cubic factor has discriminant 27(4-c²) and its square resultant with X±2 is (c∓2)². Their j-product is therefore the rational number
$$
  \frac{6912^2(25-4c^2)^3}{(4-c^2)^4}
  =-\frac{6912^2 q(4q-1)^3(q-4)^3}{(q-1)^8}.
$$
It must be an integer for an E₀-isogenous factor to exist. Write k=a/b in lowest terms with b positive and a≠0. If p divides a³-b³ then both a and b are p-units. Any such p>3 makes the two numerator factors 4q-1 and q-4 units while q-1 is not a unit. At p=3, divisibility implies a≡b modulo 3, so v₃(q-1)≥2 because their cube difference has the further factor a²+ab+b² divisible by 3. Each of 4q-1 and q-4 then has valuation exactly one. The product has valuation 6+3+3-8v₃(q-1)<0. At p=2, both a,b are odd and 4q-1,q-4 are units. Now v₂(6912²)=16 gives v₂(a³-b³)≤2. Consequently |a³-b³|∈{1,2,4}. Two distinct positive nonzero cubes differ by at least seven. For a negative, |a|³+b³≤4 implies |a|=b=1. Only k=-1 remains.

For k=-1 the genus-two model reads V²=1-16z⁶. Two rational maps are
$$
 (x,y)=(-16z^2,16V),\quad (x,y)=(1/z^2,V/z^3).
$$
The respective targets are y²=x³+256 and y²=x³-16. Each map has degree two and the sign change z↦−z fixes one pullback differential while negating the other, so they give the full genus-two isogeny decomposition over Q. At the good prime 7 the traces of E₀ and these two curves are -1,5,1 respectively, by direct residue counting. Hence neither is Q-isogenous to E₀. This completes the remaining rank calculation.

Finally the two independent maps form a saturated free basis. The morphism degree is a positive quadratic form modulo constants; it is the degree of the pulled-back origin divisor and satisfies the parallelogram identity for maps into an elliptic curve. Its two basis candidates have degree two. They are orthogonal because the rational sign change t↦−t fixes the second map and negates the first. In any larger rank-two lattice, a nonzero coset could be translated to free coordinates of absolute values at most 1/2, making its integral degree at most one. A nonconstant map of degree one from a smooth genus-four curve to an elliptic curve is impossible. The torsion subgroup consists precisely of the three flexes.

At k=0 the second function u equals ±1 on both components, and k=1 gives u=±t, so these values do not give an independent second map. The parameter k=∞ would interchange a vanishing factor with the first projection and gives the k=0 degeneration after exchanging the projections. Projective points at parameter or conic infinity are included in the smooth function-field statements. The rank and saturation assertions concern the rational function field, not its numerical specializations and not the full cube-square target.

A background reference for the integrality of singular moduli is J. S. Milne, *Modular Functions and Modular Forms*, Corollary 12.9, https://www.jmilne.org/math/CourseNotes/MF.pdf . The invariant and trace arithmetic is reproduced in rank_checks.py.
