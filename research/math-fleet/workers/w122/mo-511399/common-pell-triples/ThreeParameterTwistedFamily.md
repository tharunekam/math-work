# Four positive inputs in three independent integer parameters

Fix any λ≥2 and set μ=λ²−1. Choose k to be any positive odd integer congruent to −1 modulo μ. Set h=Uₖ₋₁(λ), z=Tₖ(λ), so z²=1+μh² and h≡−1 mod μ. The last congruence follows because Uₖ₋₁ has only even powers for odd k and Uₖ₋₁(1)=k. Let B=μh and N=2h+1, and take

$$P_0=λ−1,\qquad P_1=(4h+1)(λ−1)−2,\qquad P_{j+2}=2NP_{j+1}−P_j.$$

Define the following integers:

$$X_j=\frac{(h+1)P_j²}{μ}−1,\quad w_j=\frac{(h+1)P_jP_{j+1}}{μ}−N,\quad S_j=\frac{P_j+P_{j+1}}2,\quad C_j=S_j²−μ.$$

For every j≥1 with h|4(j+1)(j+1−λ) the coefficient triple (1,B,Cⱼ) has four distinct positive integral inputs h,Xⱼ,wⱼ/h,Xⱼ₊₁. In particular j=λ−1+mh works for every m≥0. Thus λ can grow arbitrarily, each λ has infinitely many eligible k, and each permitted λ,k has infinitely many admissible j.

**Proof.** Write pⱼ=Pⱼ/2, qⱼ=pⱼ₊₁−Npⱼ and K=4(h+1)/μ. The initial values are p₀=(λ−1)/2 and q₀=h(λ−1)−1. The norm equation q²−4h(h+1)p²=1−μh is preserved by p′=Np+q, q′=4h(h+1)p+Nq. Therefore 1+Xⱼ=Kpⱼ² and 1+B Xⱼ=qⱼ². Consecutive P values have the same parity. The invariant also gives wⱼ²−XⱼXⱼ₊₁=K and

$$C_j=1+B+Bw_j/h=(X_j+X_{j+1}+2w_j)/K.$$

At Xᵢ, i=j,j+1, the cubic square root is ±pᵢqᵢ(wⱼ+Xᵢ). At h its square root is z[(N+1)qⱼ+BKpⱼ]/2 by expansion. Rational square roots of an integral product are integers. The regular identity at R=wⱼ/h is (1+R)(1+BR)=1+CⱼR. Modulo h, Pⱼ≡λ−1−2j. Since (μ,h)=1, the regularity condition is exactly h|4(j+1)(j+1−λ). For j≥1 one has Xⱼ>h and pⱼ₊₁≥Npⱼ>0 from the recurrence. These imply h<Xⱼ<R<Xⱼ₊₁ when R is integral.

For instance λ=5,k=5 gives h=9701. At j=4 the coefficients are (1,232824,30976874059777691980833080774302716065586689857). The four inputs, in increasing order, are 9701, 33260400110322237962868989358918935582051, 133048457460475260200121468466750489921943, and 50087023915228479681686450892447310626129276378632.

**Two optional further inputs.** For S=Sⱼ and m=λ+1, set x=(S−λ−2)/(2m). For m=λ−1, set x=(S−λ+2)/(2m). In both cases 1+Cⱼx=(1+x)(S−m)². Every positive integral such x gives a further input exactly when 1+Bx is square, subject to distinctness. The first formula specializes to Dujella's 666 at λ=3,h=1,j=4. The earlier (1,8) examples and their original attribution are recorded in PronicFamilySpectrum.md. The sufficient k progression above can be relaxed: an adjacent pair is integral exactly when M=μ/gcd(λ−1,2)² divides h+1, since gcd(Pⱼ,Pⱼ₊₁)=gcd(λ−1,2) by the unimodular recurrence. In particular λ=3 allows all positive odd Pell heights, including h=1.

## Rational shape and bounded fixed indices

The same identities allow rational λ=u/v>1 with coprime positive u,v. Take integral h,B=(u²−v²)h/v² and z²=1+Bh, so h=v²d₀ with d₀ a positive integer. Work instead with P′ⱼ=vPⱼ, which start at u−v and (4h+1)(u−v)−2v. The neighboring inputs are integral exactly when M=(u²−v²)/gcd(u−v,2)² divides h+1. Consequently (u²−v²,h)=1: in the odd/odd case M is even and hence h is odd. Multiplying the formula for wⱼ by u²−v² shows that h|wⱼ is equivalent to

$$h\mid 4v(j+1)\bigl(v(j+1)−u\bigr).$$

In this paragraph h|w means w/h integral, and w itself is integral by the neighboring condition. On any such positive chart Cⱼ=1+B+B(w/h) is automatically integral. For J=j+1≠0 off the integral diagonal J=λ, we have v|4J and

$$d_0\mid |(4J/v)(vJ-u)|,\qquad λ²≤1+4d_0+4/v²≤5+16|J|(|J|+λ).$$

In particular λ<18|J|, giving a finite effective all-parameter search at each fixed off-diagonal index. At j=−1, w=−h so the regular input is negative.

**Finite control.** The accompanying positive search tries every integer 2≤λ≤200, Pell heights through 100 decimal powers, signed |j|≤500 and C≤10¹²⁰⁰. The monotone growth in each direction beyond j=0 or j=−1 follows from the displayed recurrence; a coefficient beyond the cap ends that half. The 1,293 distinct four-input triples each have all four products checked directly. Among the 624 integral positive plus and 756 minus candidate inputs, only Dujella's 666 added a fifth; two coincident controls were also recovered. This tests those two moving formulas and does not assert completeness of the fibers.
