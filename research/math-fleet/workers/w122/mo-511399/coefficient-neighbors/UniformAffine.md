# The only affine moving mark on a two-height Pell family

Fix distinct positive integer coefficients a<b and distinct positive integral heights u<v. Vary the positive integral coefficient c, requiring both u and v to remain square inputs of F_c(x)=(1+ax)(1+bx)(1+cx). If a fixed affine function x=pc+q with p,q∈Q and p>0 gives another positive integral square input at infinitely many such c, then necessarily

    x=(c−a−b)/(ab).

This formula always satisfies (ab)²F_c(x)=((c−a)(c−b))². To give an integral input it requires c≡a+b (mod ab). For constant positive inputs only u and v can persist on an infinite sequence. The proof places no bound on a,b,u,v,c or the heights of p,q.

## Integral points force a rational section

Write z for the transcendental replacement coefficient, dᵤ=sf((1+au)(1+bu)) and dᵥ=sf((1+av)(1+bv)). The two required square conditions give the field K=Q(z)(√[dᵤ(1+uz)],√[dᵥ(1+vz)]). Over the algebraic closure this degree-four cover of the z-line has ramification index two at −1/u, −1/v and infinity. It has genus zero by Riemann–Hurwitz and exactly two geometric points above infinity, each with ord(z)=−2. All finite positive integral replacements lift to integral points of the two simultaneous equations after clearing fixed denominators.

Given any polynomial x(z)∈Q[z] for which F_z(x(z)) is nonzero, its valuation at the two infinities is even because it is a rational function of z. A nontrivial geometrically connected quadratic extension of K obtained by adjoining its square root therefore has four geometric points above infinity. Siegel's theorem gives only finitely many integral points on the resulting affine curve. To see the integral-point condition directly, take the integral closure of Q[z] in the function field, clear finitely many coefficient denominators from a generating set, and use the monic integral equations to see that any rational evaluation at an integer z has bounded denominators. Equivalently, use the simultaneous affine square equations and normalize away from their finitely many singular fibers. If the quadratic extension merely enlarges the constant field, no nonbranch rational specialization can lie on it. An infinite sequence consequently forces F_z(x(z)) to be a square in K. This argument applies to every polynomial x(z); the remaining root pairing classifies affine x.

The four rational squareclasses that become squares in K are represented by 1, dᵤ(1+uz), dᵥ(1+vz) and dᵤdᵥ(1+uz)(1+vz), modulo squares in Q(z). This follows by the three quadratic subfields of the biquadratic extension. For constant positive x, the only branch root of the linear polynomial F_z(x) at a finite point is −1/x, which forces x=u or x=v.

## Classification by the four roots

For x=pz+q and p>0, the three factors 1+ax, 1+bx and 1+zx have degrees one, one and two. The two linear roots are distinct. The total degree is four, so only the untwisted squareclass or the product of the two linear twists is possible.

In the untwisted case, the quadratic must vanish at each of the two linear roots. Where x=−1/a, the factor 1+zx vanishes only at z=a. Similarly x(b)=−1/b. The line through these two values is precisely (z−a−b)/(ab).

For the product twist, the six roots after including 1+uz and 1+vz must pair to give even multiplicities. Among the four linear roots, the two coefficient roots are distinct and the two prescribed-height roots are distinct. At least one coefficient root must therefore equal a height root. If there is exactly one such equality, the quadratic must vanish at each of the other two linear roots. Write b′ for the remaining coefficient and v′ for the remaining height. This forces x(b′)=−1/b′ and x(−1/v′)=v′, hence p=−v′/b′<0.

If both pairs of roots coincide, the quadratic 1+qz+pz² must have a double root; thus q²=4p. At a matched coefficient a′ and height u′, x(−1/u′)=−1/a′. After eliminating p,

    (a′q−2a′u′)²=4a′u′(a′u′+1).

A positive integer that is a rational square is an integer square, while n(n+1) lies strictly between n² and (n+1)² when n≥1. This contradiction completes the classification. AffineReplacements.lean checks the five algebraic and order identities used here with Lean 4.33.1. The geometric and integral-point arguments are given in prose.

## Rank of the replacement surface

In monic coordinates X=abzx the roots over Q(z) are −ab,−az,−bz. The finite fibers at z=0,a,b are type I₂. At infinity use X′=X/z², Y′=Y/z³. All pairwise root differences vanish once, giving an I₀* fiber. The rational elliptic surface has geometric rank 10−2−3−4=1 by Shioda–Tate. The single twists by dᵤ(1+uz) and dᵥ(1+vz) move the I₀* fiber from infinity to −1/u and −1/v respectively, leaving the three I₂ fibers. Each is therefore rational of geometric rank one. The corresponding sections of each surface are P₀ at x=0, Pᵤ at x=u and Pᵥ at x=v. Since an I₀* additive fiber in characteristic zero has torsion-free identity component and formal kernel, its component group bounds geometric torsion by four. Full 2-torsion is already present and none of the three displayed points is 2-torsion. Each of the three ranks is thus attained over Q(z).

Over K the only singular fibers are the twelve I₂ fibers above 0,a,b. The cover is unramified there. The ramified quadratic pullback at infinity gives good reduction, and branching above the other two places occurs at good fibers. The base has genus zero, and the Euler number 24 gives a K3 surface. The geometric Picard rank is at most 20, hence Mordell–Weil rank is at most six. Decomposition under the four characters of the biquadratic Galois group leaves at most three extra rational directions, all in the twist by dᵤdᵥ(1+uz)(1+vz). These rank statements apply even when there are only finitely many integral coefficients on the prescribed Pell family. For fiber types, Shioda–Tate and height theory see Schütt and Shioda. https://arxiv.org/abs/0907.0298

## All polynomial abscissae already on the original z-line

The same surface gives a uniform classification before either Pell extension. Over Q(z), the only polynomial abscissae of F_z(x)=y² are −1/a, −1/b, 0 and (z−a−b)/(ab).

Indeed the root lattice A₁³⊕D₄ has determinant 32. The rational elliptic surface has unimodular Néron–Severi lattice and geometric torsion of size four. Its rank-one free lattice therefore has determinant 1/2. The section P₀ misses O at each finite place and infinity. It is on the nonidentity component at z=0 and at the I₀* fiber at infinity, and on the identity component at z=a,b. The correction terms 1/2 and 1 give h(P₀)=1/2. Thus P₀ generates the free lattice even over the algebraic closure of the constants. Its double has normalized abscissa

    x(2P₀)=[z²−2(a+b)z+(a−b)²]/(4abz).

In the minimal monic coordinates at infinity the abscissa of 2P₀ has limit 1/4. On the smooth part of the cuspidal reduction it is therefore nonzero in the additive group. Every nP₀+T with n nonzero misses O at infinity, since twice this point reduces to n times the nonzero additive value. If its normalized x is polynomial, it also misses O at finite places, giving h≤2 and |n|≤2.

For n=1, translating by the three nonzero 2-torsion points gives the three cyclic expressions (z−a−b)/(ab), (a−b−z)/(bz), (b−a−z)/(az). Only the first is polynomial. For n=2 the displayed expression has a pole at z=0. Its three translates have poles at z=a+b, a−b and b−a respectively. Indeed x(2P₀)+1/z, x(2P₀)+1/a and x(2P₀)+1/b have square numerators (z−a−b)², (z+b−a)² and (z+a−b)² over 4abz. Substitution into the 2-torsion translation formula shows the indicated poles survive, since the relevant factors z−a or z−b there are nonzero. Finally the finite torsion abscissae are −1/a,−1/b,−1/z. This proves the polynomial list.
