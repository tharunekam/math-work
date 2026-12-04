# Fixed displacement and arbitrary elliptic parameter curves

This addendum completes the translated-section argument for the case where the new source points are P+J and P−J with fixed nonzero displacement J, and P sweeps a real Fermat elliptic curve of constant nonzero gap. All traces are the mixed prescribed sums 2P on the source and 3P on the other axis. A rational-function completion cannot have a specialization with nine finite positive distinct roots.

At a positive specialization the three source logarithms lie in the interval (0,T/3). The trace-two equality makes the old one their arithmetic mean without any wrap. Consequently the displacement has a representative h with 0<|h|<T/6, where T denotes the real period of the source curve in the coordinate of `real_trace.md`. Zero displacement would have repeated the two companions. A real scaling of the curve preserves normalized circle distances, even when its sign changes. By one such scaling work on v³−l³=26/27, and choose the moving old point P=(1/3,1), writing the lower coordinate first and using the chosen shared upper axis. If the other coordinate was shared, first exchange the two axes and the sign of the gap. The old point can take this value because the old map covers the entire real group. We only use positivity at the original specialization; all coordinates of the claimed section would be real at this test specialization whenever finite.

Write θ=L(P). The old ratio (1/3)³<1/2 and the half-arc calculation give T/6<θ<T/3. With r the upper coordinate of the point at θ−|h|, and s its counterpart at θ+|h|, we have r>1>s>0. Indeed θ−|h|>0 and θ+|h|<T/2, before the upper coordinate reaches zero at 2T/3. The bounds below apply throughout 0<|h|≤T/6.

**The product interval.** Put w=rs. Near h=0 the product is strictly greater than 1. In fact the derivatives in the logarithm coordinate are v'=−l² and l'=−v², giving (log v)''=l(2v³−l³)/v²>0 at P. To see that w cannot cross 1, the Vieta relation for trace two in `multiplier_sections.md` gives

    z=r³+s³=(592704w³−1417500w²+1528800w−406250)/148877.

Here the anchor is −2P, namely ((a⁴−2a)/(1+a³),(1−2a³)/(1+a³)) at a=1/3. The polynomial gives z=2 at w=1, forcing r=s=1 for positive r,s, impossible. Continuity now shows w>1.

We can bound r by its value at |h|=T/6 since the upper coordinate decreases with θ. Let U=(u,v) be the half-arc point, with u³=26/27 and v³=52/27. The line through P and −U=(−v,−u) has lower coordinate mx+n as a function of the upper coordinate x, where m=(1/3+v)/(1+u) and n=1/3−m. Since 49/50<u<1 and v<5/4, we have 1/3<m<4/5 and −7/15<n<0. The third upper coordinate on the line is x₃=3m²n/(1−m³)−(1−u). Thus

    0<−x₃<3(4/5)²(7/15)/(1−(4/5)³)+1/50<93/50.

The upper coordinate of P−U is −mx₃−n<(4/5)(93/50)+7/15<2. It follows that r<2, so 1<w<2.

**Absence of a real completion at the test point.** Substitute z(w) above into the monic degree-30 trace-three polynomial F(b,w,z) of `multiplier_sections.md`. The exact factorization of its discriminant in b has factors of degrees 1,1,3,9,60. The only factor with a real zero in [1,2] is w−1, as checked by Sturm counts. At w=2 the polynomial in b has no real root. Its degree and root count stay constant on (1,2], excluding a real root for the test value w. Since r,s are regular, a rational-function b would specialize regularly by monicity. This is a contradiction. The exact program and output are `fixed_displacement.gp` and `fixed_displacement.txt`.

## Consequence for any elliptic curve as parameter

Let C/Q be an elliptic parameter curve and E/Q any constant-gap Fermat elliptic curve. Three rational maps C→E defining a trace-two strip extend to morphisms by properness and smoothness of the domain. Suppose one is nonconstant. Each is the sum of a rational constant point and a homomorphism. The nonzero homomorphisms are isogenies. Pick a generator φ of Hom_Q(C,E), a rank-one free abelian group: composing with the dual of any one nonzero Q-isogeny embeds this group into End_Q(E)=Z. This last equality follows from complex multiplication by Z[ω] and the nontrivial action of complex conjugation on ω. The three homomorphisms and translations must have the form

    [k]φ+A,   [k−d]φ+B,   [k+d]φ+2A−B.

The real identity component of C maps onto E(R), since a nonzero isogeny is a local diffeomorphism at the identity and E(R) is a connected compact circle. For d=0 the multiplier k is nonzero and the preceding fixed-displacement proof applies. For d≠0 use the collision argument in `translated_sections.md`, with the following residue-field verification for the new base. Write m=deg φ and ψ:E→C for the dual Q-isogeny. Every collision point C₀ with [d]φ(C₀)=B−A is ψ(X) for some X in E over the algebraic closure. That X satisfies [dm]X=B−A. Its normal closure is solvable by the same CM division-fiber argument; in particular C₀ belongs to a solvable normal extension. At a real collision point the identical local ratios follow after pullback along the étale map φ. The same real and nonsolvable specializations therefore exclude a completion.

In particular no nonconstant strip of the prescribed mixed traces on a constant source gap admits a nine-positive-root specialization in a family defined over the function field of a genus-zero or genus-one curve over Q with a rational point. A genus-zero curve supplies only constant maps to E. If a strip is constant, the monic equation forces the third column to be constant too. This theorem does not decide whether there is an isolated rational numerical solution or a family over a higher-genus parameter curve.
