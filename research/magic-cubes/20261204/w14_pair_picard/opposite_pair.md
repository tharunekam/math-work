# The opposite pair on the symmetric Picard strip

Put f=t⁴+22t²−135 and d=4f. On E_d: Y²=X³−432d² let

    A(t)=(4(t²−4t+7)(t²+27), 8(t²+27)(t⁴−6t³+30t²−98t+81)),
    V=(f+1024, (t²+11)(f−2048)).

For a point of E_d put L=(Y−36d)/(6X), U=(Y+36d)/(6X), so U³−L³=d. Use the three rows A(t), A(−t), V, with lower roots l,l′,v and upper roots u,u′,v₊. A completed third column consists of three further roots whose cubes differ from the lower cubes by the same shift.

**Theorem.** The opposite gap D=l³−l′³=u³−u′³ has a free group of rank two over Q(t), with integral basis the two existing pairs (l,l′),(u,u′). For every nonzero rational κ, the canonical parameter curve Cκ: w³=f/κ makes the two normalized columns L/w,U/w have fixed gap 4κ. If κ is outside the cube class 2, every third column of rational functions on this same curve fails to specialize to nine finite, distinct, positive real roots. If κ belongs to the class 2, the fixed gap is a rational cube and Fermat's theorem for exponent three precludes even a single positive rational row. Thus this construction gives no rational-function solution with a positive rational specialization on any of its canonical parameter curves. Isolated completions on individual numerical fibers remain open.

On the original t-line the all-height conclusion also holds after arbitrary rational reparameterization, provided the first two new roots descend to rational functions of t. This additional assertion requires only that the last root be defined on the rational reparameterization.

## Full opposite group

Use E_D with the same Weierstrass convention. A pair b³−c³=D corresponds to W(b,c)=(12D/(b−c),36D(b+c)/(b−c)). Let P=W(l,l′), Q=W(u,u′). After multiplying D by a rational-function cube its polynomial model is

    g=−4t(3t²+49)(t²−8t+19)(t²+8t+19)(t⁴+46t²+1)(t⁶+t⁴−53t²+243)/27.

There are 17 finite simple branch points and one at infinity. Let H be the smooth projective genus-16 normalization z³=g. A rational point of E_D gives a Q-map H→E₁ equivariant for cubic deck rotation, by trivializing the twist. Every constant such map takes its value in the rational fixed subgroup of (X,Y)↦(ωX,Y); this contains only the origin because the points at X=0 have ordinates ±√−432. Torsion sections are therefore zero. For an independent set of r such maps there is an isogeny quotient E₁ʳ of Jac(H) over Q, since End_Q(E₁)=Z and a combination with zero induced homomorphism would yield a constant section after clearing denominators. This gives a numerical rank bound from ordinary good reduction: the degree-two elliptic Frobenius polynomial must occur to power at least r in the Jacobian polynomial. Its nonzero root modulo p is the elliptic trace a_p and the Cartier polynomial of the curve must contain this root to multiplicity at least r. This uses the Frobenius-polynomial factor over the integers before reduction and does not require separability of reduced individual maps.

At p=13 the elliptic trace is 5. For k=1,2 a basis of each character space is tʲdt/zᵏ for 0≤j<ceil(17k/3)−1; the two dimensions are 5 and 11. The (i,j)-entry of the Cartier matrix in one-based indices is the coefficient of t^(13i−j) in g^(4k). The even and odd one-based indices split because g is odd and 4k is even. The four multiplicities of the root 5 are 0,0,0,2. Hence the rank is at most two.

For any section the degree of H→E₁ is the rational-function height of Y/(36D) on the t-line. Indeed the normalized elliptic ordinate has degree three, and H has degree three over the t-line. Degrees at P,Q,P+Q are 6,6,8. The degree Gram matrix is [[6,−2],[−2,6]], positive definite, giving rank two. Twice the degree pairing is integral on the full group and its determinant on the known subgroup is 128, so only prime two can divide its index. A half of P or Q would have nonintegral degree 6/4. A half of P+Q would specialize at t=1 and reduce modulo 5 to a half of (2,0) on a smooth group of order 6; its nonzero two-torsion point is not divisible by two. Every index-two divisibility is accounted for by these three classes modulo 2. This proves saturation.

## Passage to arbitrary fixed-gap classes

Write K=Q(t) and L=K(w), w³=f/κ. A pair of roots in the third column over L can be multiplied by w to give a pair of gap D. I claim E_D(L)=E_D(K) whenever κ is outside class 2.

For e=1,2 consider E_{D(f/κ)ᵉ}. A nonconstant rational section induces a Q-map from the normalization of z³=gfᵉ to E_{1/κᵉ}, by dividing its abscissa by z² and its ordinate by z³ after the harmless cube scaling from D to g. The associated Jacobian has good reduction at each prime outside S={2,3,5,7,11,17,19,37}: the leading coefficients are units, the joint support of gf is separable mod p, and the cover is tame. At branch exponents one or two its normalization is smooth locally. At infinity the degrees are respectively 21 (unramified) and 25 (exponent two in a reciprocal coordinate). If a prime outside S divides the cube-free class of κ, inertia is trivial on the source Tate module and has no invariants on the target. Indeed the target is the cubic twist of E₁ with primitive order-three inertia, whose elliptic automorphism satisfies T²+T+1=0. This excludes both rational ranks.

For the 3⁸ classes supported on S, use the isomorphic cover z³=κ^(−e)gfᵉ and constant target E₁. Write gfᵉ=ab² with (a,b)=(gf,1) or (g,f). For k=1,2 the regular differential basis is

    tʲ b^floor(2k/3) dt/zᵏ,   0≤j<ceil(k deg(ab²)/3)−1−floor(2k/3) deg b.

Regularity at the finite branch places and infinity gives the bounds; the dimensions sum to the genus. At each good p≡1 mod 3 the entry (i,j) of the Cartier matrix is the coefficient of t^(pi−j) in

    κ^(−ek(p−1)/3) a^(k(p−1)/3) b^(((2k) mod 3)(p−1)/3).

The full pth power of b in the k=2 block is removed by Cartier. The rank criterion above applies independently for each κ. For e=1 the remaining class counts at p=13,31,43,61,67,73,79,97,103,109 are 4374,1458,972,648,216,72,24,8,3,1, the last class being κ=2. For e=2, the prime 31 alone excludes all three possible scalar classes. This proves vanishing of both off-diagonal rational ranks for every κ outside class 2. The case κ=2 is already covered by the positive rational specialization obstruction in the theorem.

For integral descent, extend the constants to k=Q(ω). The anti-invariant part under complex conjugation injects up to isogeny into the invariant part by the CM endomorphism 1+2ω. Thus both vanishing assertions persist over k(t). On the rationalized point group over k(t,w), cubic deck rotation commutes with CM; its two nontrivial eigenspaces identify with the groups of the two twists just considered, up to tensoring with Q. Explicitly, divide the two coordinates of a point of E_{D(f/κ)ᵉ} by w^(2e),w^(3e) to get that character. Conversely clear denominators in its character projector and kill any torsion in the character relation before applying the inverse scaling. Hence for each actual point T on E_D over k(t,w), σT−T is torsion. Take a geometric place t²=5: f has a simple zero, g is a unit and the twist E_D has good reduction after the base-field cube scaling. The extension is totally ramified and σ acts trivially on residues. The difference reduces to the identity. The characteristic-zero formal group has no nonzero torsion, forcing σT=T. Taking conjugation invariants now gives the claimed integral equality.

## The remaining entry

Let z,z′ have gap D, with W(z,z′)=mP+nQ. The prospective third root has cube F=(z′)³+v³−(l′)³ after multiplying all normalized roots by w. A zero F yields a zero root. If F is a nonzero cube in L, all geometric places of K outside the four roots of f and infinity have valuation of F divisible by three. Over a rational reparameterization on which z,z′ already descend there can instead be at most two exceptional places: a connected cubic radical cover of the line dominated by a rational curve has genus zero, and its geometric branch count is two.

For clarity, here is the height bound with either number h₀=2 or 5 of exceptions. Put A=(l′)³−v³, B=l³−v³ and adjoin the cube roots of A,B,D to the complex function field in one connected normalization C, of degree h. Let N count base branch places, sᵣ and sᵤ count the ramified and unramified places among the zeros and poles of A/D or B/D. Computation gives N=sᵣ=66 and sᵤ=4, including infinity. On v₁³−v₂³=1 define maps S=(z,z′)/∛D and R=(∛B,∛A)/∛D; the quotient map ν=v₂³ has degree nine, with branch values 0,−1,∞. Rotation ρ simultaneously scales both Fermat coordinates by ω.

Over a zero of S−ρʲR outside these bad and exceptional places, ν is unramified and the intersection multiplicity is the order of ν(S)−ν(R)=F/D. It is a multiple of three, since D is a cube on C. The total ramification of each nonconstant difference map is 2g(C)−2. Summing e−1 over its zero fiber gives at least 2/3 of its degree less 2/3 times the size of the exceptional set upstairs. Thus its degree is ≤3g(C)−3+h(sᵣ/3+sᵤ+h₀), also valid for a constant difference. By the degree pairing and 1+ρ+ρ²=0 the three difference degrees sum to 3(deg S+deg R). Riemann–Hurwitz gives 2g(C)−2=h(−2+2N/3). As 9 deg R=hH(A/D) and 9 deg S=hH((z³+(z′)³)/D), this bounds the latter height by

    9(N−3+sᵤ+sᵣ/3+h₀)−H(A/D).

Here H(A/D)=30, so the height caps are 789 and 816. The height H((z³+(z′)³)/D) on the coefficient lattice has Gram matrix three times [[6,−2],[−2,6]]: the Fermat ordinate cube has degree nine and the elliptic Weierstrass ordinate has degree three. The smaller eigenvalue is 12. Thus m²+n²≤65 for two exceptions and ≤68 for five.

All 216 pairs with 1<m²+n²≤68 appear exactly once in the branch table. Each row gives three distinct finite residues mod one prime, with f nonzero, D regular and nonzero, F vanishing simply. The calculation of each derivative was repeated with PARI's native elliptic operations over a formal parameter and exhaustiveness of the index list checked afresh. The maximum prime is 523. These computations occur on the smooth generic reductions with finite final coordinates, giving the primitive Gauss reduction of the rational function. At a residual point its order equals the sum of the characteristic-zero divisor orders in that residue disk: factor primitive homogeneous numerator and denominator over a splitting field, reduce the primitive linear factors and subtract multiplicities. Three distinct disks of order one force three geometric characteristic-zero places of nonmultiple-of-three order, ruling out rational reparameterization. For Cκ any one disk suffices: f and its leading coefficient reduce to a nonzero unit there, and the disk contains neither a branch root of f nor infinity.

The zero lattice vector is the point at infinity. The positive unit generators reproduce two roots of an old column. Negation exchanges and negates the two unsigned roots of an old pair. These signs violate the requirement that all nine unscaled roots share the sign of w at a positive specialization. Consequently none of the unit vectors provide a new positive, pairwise distinct completion.

## Reproduction

From this directory use the archived PARI runtime with `LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu`. Run `pair_rank.gp`, `height_bound.gp`, and `all_cubic_sieve.gp` using `../elliptic/runtime/usr/bin/gp -fq -s 256M`. Run `python sift_twists.py` on the resulting twist table. The branch table regenerates with `python third_roots.py`; it reuses the arithmetic in `global_after6/all_axis_branch.py` and `highrank_after6/cubic_radical_sieve.py`. Run `replay_branches.gp` for a separate formal-series verification of the entire table.
