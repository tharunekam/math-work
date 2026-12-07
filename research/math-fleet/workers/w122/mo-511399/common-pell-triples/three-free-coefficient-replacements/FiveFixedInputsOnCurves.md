# Finiteness on every algebraic coefficient curve with five prescribed inputs

**Theorem.** Fix five distinct positive rational numbers \(h_1,\dots,h_5\) and an algebraic curve \(V\) over \(\mathbb Q\) in coefficient space \(\mathbb A^3\). There are only finitely many positive integer triples \(a<b<c\) on \(V\) for which every \((1+h_i a)(1+h_i b)(1+h_i c)\) is a rational square. All three coefficients may vary. There is no restriction on the degrees of equations defining \(V\) or on the sizes of its integral points.

In particular, if infinitely many distinct integral coefficient models retain five prescribed inputs, their Zariski closure has dimension at least two. Finiteness for models lying on a chosen curve supplies no numerical height bound.

## Integral points on the cover

Suppose an infinite set of triples exists. On \(V\), adjoin coordinates \(Y_i\) satisfying \(Y_i^2=(1+h_i a)(1+h_i b)(1+h_i c)\). This is a finite cover. The allowed triples have rational lifts. Writing \(h_i=u_i/v_i\) in lowest terms, \(v_i^3Y_i^2\) is an integer at every lift, so the denominator of \(Y_i\) is uniformly bounded. After fixed coordinate scalings all these affine points are integral. The positivity assumptions make all five factors on the chosen triples nonzero.

Discard the finitely many singularities and component intersections. Choose a geometric irreducible component containing infinitely many rational lifts. It is defined over \(\mathbb Q\), since these points are Zariski dense on a curve and fixed by Galois. Its three coefficient functions are pairwise distinct, and at least one is nonconstant. Siegel’s theorem gives a genus-zero smooth projective normalization \(X\) and at most two geometric points outside its affine normalization. The rational lifts give \(X(\mathbb Q)\ne\varnothing\), so \(X\simeq\mathbb P^1_{\mathbb Q}\). [Siegel’s criterion for an affine curve and its normalization](https://doi.org/10.1007/s00209-022-03030-7)

The set of missing points is nonempty because a nonconstant coefficient has a pole. If there are two and both are rational, write them as \(P,Q\) and choose a rational function \(u\) with divisor \(P-Q\). Both \(u\) and \(u^{-1}\) are regular on the affine normalization. Each is integral over the coordinate ring of the original affine component, so each satisfies a fixed monic polynomial whose coefficients are polynomial functions of the affine coordinates over \(\mathbb Q\). Evaluating at the given points, those coefficients have uniformly bounded denominators. Clearing one fixed denominator and using the rational-root theorem bounds the denominator of every value of \(u\), and likewise of \(1/u\). Thus the coprime numerator and denominator of \(u\) are both bounded. As \(u\) has degree one, only finitely many points arise, a contradiction. [Degree-zero divisors on a genus-zero curve](https://stacks.math.columbia.edu/tag/0C6M)

The remaining possibilities are one missing point, or two missing points conjugate over \(\mathbb Q\). In the second case, each coefficient function, being defined over \(\mathbb Q\), has equal pole orders at the two conjugate points. In both cases one of the coefficient functions \(F\) has a pole divisor dominating the pole divisors of both other functions \(G,H\). Put \(d=\deg F>0\). Every pole of \(G\) or \(H\) is a pole of \(F\), and each nonzero difference \(F-G,F-H\) has at most \(d\) zeros counted with multiplicity.

## Ramification and coincidence points

Let \(s\le2\) be the number of poles of \(F\). The pole fiber contributes \(d-s\) to the ramification of \(F:X\to\mathbb P^1\). The total ramification is \(2d-2\), so the sum over finite fibers is at most \(d+s-2\le d\). [Riemann–Hurwitz formula in characteristic zero](https://stacks.math.columbia.edu/tag/0C1B)

In a finite fiber with multiplicities \(e_P\) and ramification \(R=\sum_P(e_P-1)\), the number of points of odd multiplicity is at least \(d-2R\). This follows by summing \(e-\mathbf1_{e\text{ odd}}\le2(e-1)\). The five distinct fibers \(F=-1/h_i\) therefore contain at least \(5d-2d=3d\) distinct odd-multiplicity points in total.

At such a point \(G,H\) are finite. Since \((1+h_i F)(1+h_i G)(1+h_i H)\) is a square in the function field, at least one of \(G,H\) also takes the value \(-1/h_i\). Each odd point is consequently a zero of \(F-G\) or \(F-H\). These two functions together have at most \(2d\) zeros. The contradiction proves the theorem.

**One-pole consequence.** Three pairwise distinct coefficient polynomials, at least one nonconstant, cannot make all four products identically square for four fixed distinct nonzero inputs, provided all factors are generically nonzero. On the parameter line there is one pole, so finite ramification is at most \(d-1\). The four fibers have at least \(2d+2\) odd points against the same \(2d\) coincidence bound.

**More factors.** The integral-curve argument works with \(m\) pairwise distinct coefficient functions and \(m+2\) fixed inputs, if the product of all \(m\) factors at each input is square and generically nonzero. The odd-fiber lower bound is \(m d\), whereas the other \(m-1\) coefficient functions supply at most \((m-1)d\) coincidence points.
