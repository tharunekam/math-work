# Independent center and stress derivation for the split nodal pencil

Let the positive parameter in the preceding split nodal normalization be v, write s=v^(1/3), w=s² and S=(v⁻¹−v)/2. Rescale the smooth-group label by z=s⁴Z. A cell uses three normalized labels a,b,d with abd=1. For any positive label Z put u=s(w+Z), k=1−w²Z and t=k/u. The coordinates of the support line and its signed normal length are

    N=(4u²k, 2u(u²−k²), k(u²−k²)+S u(u²+k²)),
    D=2u(u²+k²)=2s(w+Z)(1+w³)(1+w Z²).

The denominator u is positive on this witness family. Dividing the line equation N_x c_x+N_y c_y−N_h=0 by u³ shows that its half-angle t is a root of

    t³−(2c_y+S)t²+(4c_x−1)t+(2c_y−S).

For three distinct values t_i, Vieta gives the center directly. It has coordinates c_x=(1+Σ_{i<j}t_i t_j)/4 and c_y=(Σ_i t_i−S)/2. With e1=a+b+d, e2=ab+bd+da, and P=(w+a)(w+b)(w+d), define

    U=−4w(1+w³)−e2 w²(w³−1)+e1(w³−1)
    V=1−w⁶+e2 w(3w³−1)+e1 w²(w³−3).

Direct substitution gives c_x=−U/(4wP) and c_y=−V/(4s³P). The characteristic-zero symbolic checker verifies both identities and the remaining Vieta coefficient independently after putting d=1/(ab). Consequently the actual squared radius term is (wU²+V²)/(16s⁶P²). Every pair of distinct positive labels defines a pair of nonparallel normals. In fact

    t_a−t_b=(1+w³)(b−a)/(s(w+a)(w+b)),
    1+t_a t_b=(1+w³)(1+w ab)/(w(w+a)(w+b)).

Both factors are nonzero. Distinct grid cells have distinct centers since a degree-three polynomial in t has at most three distinct roots and distinct cells have different triples of labels.

For completeness, the canonical cubic lift q(Z)=(1−Z³,Z,Z²) satisfies q(b)×q(d)=bd(d−b)(1,−e2,e1) on cells. The raw support coordinates equal Gq with G linear, independent of the label; the coordinate sections are independent because the cubic image spans its projective plane. Its determinant evaluates to −8s³(1+w³)^5. Write λ for the unique normalized left-kernel vector of the canonical triple-determinant gradients for a fixed generic grid. Under G these gradients transform by a common scalar and the same invertible linear change in each label block, so λ is unchanged. The physical 2-dimensional offset/angle variables span the projective tangent plane since the raw normal is nonzero. The coefficient of a radial offset at a label l in its cell is the third component of the cross product of the two other raw lifts. In the above orientation it is their canonical factor mn(n−m) times a scalar proportional to P with proportionality independent of the cell. Indeed a direct cofactor calculation gives this factor as 8s³(1+w³)² P. Alternatively, evaluating the physical line functional on q(−w), where the two raw normal components vanish, gives the same P dependence. Hence multiplying λ, this third component, D and the squared radius produces the exact stress word polynomials in the accompanying main computation after multiplication by ∏_l(w+Z_l). Every removed denominator is nonzero when w>0 and labels are positive. Each additional polynomial content removed from a sample must be checked for positive roots before asserting nonvanishing for that sample.

For the reduction modulo a prime p, primitive polynomials with integral coefficients suffice. If a signed characteristic-zero row has its full degree preserved at p, every primitive common divisor of it and the other signed row polynomials has degree preserved at p, by Gauss's lemma and multiplicativity of leading coefficients. Unit gcd of the reductions therefore implies unit gcd in characteristic zero. If a nonunit modular factor is removed, it needs its own exact characteristic-zero treatment. Match the *same* sign word across samples: universal failure at a fixed w means some fixed signed stress is identically zero as a rational function of (a,b,r); hence that word vanishes on every one of the witness grids in this normalization.

When all sign words are nonzero functions over the three free variables a,b,r at a given w, their product is nonzero. Choose a generic pair of constant basepoints a,b on which the product remains nonzero as a rational function of r. This choice may depend on w. The exponents in the fifteen r-parameter labels have total absolute value 40, so their common pullback chart pole degree is at most 120. In particular the existing degree d0=2,179,072 bound allows at most 120(d0+1) exceptional steps at a given positive parameter, including chart exceptions. A choice of an 18-column minor generically nonzero on this family suffices for the cofactor polynomial. Different witness grids may have different valid minors; on their common generic locus the cofactor vectors differ by a nonzero rational scalar, which preserves generic signed-stress nonvanishing.
