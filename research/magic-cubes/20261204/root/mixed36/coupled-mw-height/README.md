# A denominator bound from coherent Mordell–Weil coefficient classes

Let (X/q,Y/q,Z/q) be a positive rational completion of the fixed minimal strip, with q≥1 and positive integer numerators. Suppose the coupled sieve proves that the six direct-curve coefficients modulo M (M≥2) are congruent to the common origin, the first basis point on each factor, or the second basis point on each factor. Any completion beyond the known triples (2,9,33) and (15,16,34) satisfies

    log(q) > (5/4)(M−1)² − 10.

The logarithm is natural. In fact one can replace 10 by log(8652)+0.56. The result is strongest for the least common denominator.

## From coefficient residues to canonical height

On the factor y³−x³=721 let P,Q be the images of (2,9),(15,16). They form a full free basis by the direct-basis certificate. Write R=n₁P+n₂Q for the first pair of a new completion. The reduced coefficient pair modulo M is one of (0,0),(1,0),(0,1). An affine pair has finite Weierstrass coordinates, so R cannot equal the origin. If R were P or Q, then the remaining rational root would be uniquely determined by z³=x³+35929 and the injectivity of cubing. Thus R differs from its selected representative. At least one coefficient has absolute value at least M−1; in the origin class the bound is M.

On the model V²=U³+B with B=−432·721² the Weierstrass coordinates of the generators are (1236,40788) and (8652,804636). Their joining line has slope 103, giving U(P+Q)=721. With h(R)=log max(|numerator U(R)|,|denominator U(R)|) on a reduced fraction, Voutier–Yabuta Theorem 1.3 for B<0 gives

    −log(3)/4−0.005 < h(R)/2−ĥ(R)
                      < log(|B|)/6+log(2)/3+log(3)/4.

Since |B|<2²⁸ and log(3)<1.1, the outer bounds can be replaced by −0.28 and 4. The normalization uses ĥ itself as the diagonal of the Gram matrix. [Voutier–Yabuta, Theorem 1.3](https://arxiv.org/pdf/1305.6560)

After six exact doublings the reduced x-coordinate heights for P,Q,P+Q have bit lengths 8695,11064,15774. A t-bit positive integer has logarithm between (t−1)log(2) and t log(2). Using 0.69314<log(2)<0.69315, the preceding error bounds and ĥ(64R)=4096ĥ(R), the program certifies the respective open intervals (0.734,0.736), (0.935,0.937), (1.333,1.335). Polarization bounds the absolute off-diagonal Gram entry by 0.170. The first diagonal entry of G−5I/8 is positive, and its determinant exceeds

    (0.734−0.625)(0.935−0.625) − 0.170² > 0.

Therefore ĥ(R)>(5/8)(n₁²+n₂²)≥(5/8)(M−1)².

## From canonical height to the denominator

Set h=Y−X>0. The difference of cubes gives 721q³=h(3XY+h²)>h³, hence h<721^(1/3)q. The first Weierstrass coordinate is U(R)=8652q/h. Since h<8652q, its reduced logarithmic height is at most log(8652q); any common factor in numerator and denominator only improves this upper bound. The height comparison ĥ(R)<h(R)/2+0.28 now gives the stated bound. The estimate log(8652)+0.56<10 follows already from 8652<9·2¹⁰, log(2)<0.694 and log(3)<1.1.

Run `node verify.cjs` to reproduce `receipt.json`. The checker uses exact BigInt rational duplication and exact integer interval comparisons. The value of M comes from the separate coupled-sieve certificate.
