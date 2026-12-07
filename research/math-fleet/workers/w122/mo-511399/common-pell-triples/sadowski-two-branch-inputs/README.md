# Polynomial inputs with at most two ordinate branch points

On the Sadowski conic put
\[
 D=8+10v-v^2,\quad G=5v^2-2v-40,\quad F=v^4+76v^2+64 .
\]
Its coefficients are \(1,b=G/D,c=F/D^2\). Take \(x=A(v)/D(v)\) for an arbitrary complex polynomial \(A\). Thus
\[
 y^2=\frac{f_1f_2f_3}{D^6},\quad
 f_1=D+A,\quad f_2=D^2+GA,\quad f_3=D^3+FA.
\]
A nonzero product has at most two geometric branch points exactly when its odd-multiplicity places, including infinity, number at most two. Equivalently its squarefree polynomial part has degree at most two. This includes rational ordinates and all geometrically rational quadratic-ordinate covers, with no prescribed branch locus.

**Theorem.** There are effectively only finitely many \(x\in\mathbb C(v)\) with at most two poles anywhere on the parameter line for which the ordinate has at most two geometric branch points. Each has height at most 95. This includes every recurring fixed rational input on the original positive Sadowski chart at arbitrary rational parameters, allowing arbitrary quadratic ordinate covers and variable pole locations. In the full ring \(\mathbb C[v,1/D]\), there are only finitely many inputs \(x\) for which the ordinate has at most two geometric branch points; this set is effectively cut out by explicit coefficient equations. Every such input has rational-function height at most 87. In particular, the entire set of complex polynomials \(A\) satisfying this condition is finite and effective, in arbitrary degree. Every nonzero admissible numerator has degree at most 73. For rational \(A\), every coefficient is integral outside \(2,3,5,23\). For rational \(A\) of degree at most five the complete list, including the zero product, is

| Input \(x\) | Numerator \(A\) |
|---|---|
| \(0\) | \(0\) |
| \(t\) | \(v^2-6v-8\) |
| \(4t+1\) | \(3v^2-14v-24\) |
| One signed Sadowski input | \(v^2+2v-56\) |
| The conjugate signed input | \(7v^2+2v-8\) |
| \(-1\) | \(-D\) |

The first five rows have identically square ordinates. The last ordinate is zero. The fixed rational functions in the table are from Christopher Sadowski's construction, recorded in MathOverflow 511399. His fifth positive input at integral parameters has denominator \(D^5\), outside this particular numerator problem.

The finiteness over the full ring includes Sadowski's fifth section; the explicit table describes the separate low-degree slice. The theorem concerns fixed input formulas, with every possible pair of ordinate branch points allowed.

## Degree bound in characteristic zero

For \(K=\mathbb C(v)\), put \(P=6D(v-4)(v+2)F,\ Q=4DvG^2,\ X=GF(D+A)\). The original monic equation has roots \(e_i=0,P,Q\) and \(Y^2=X(X-P)(X-Q)\). Indeed \(X=GF f_1,\ X-P=Ff_2,\ X-Q=Gf_3\), so its right side is \((GF)^2f_1f_2f_3\). The [preceding certificate](../sadowski-all-recurring-origins/README.md) gives \(h(Q)=7\), \(h(\lambda)=6\) for \(\lambda=P/Q\), and the factored root differences. There are at most fifteen distinct finite roots of \(PQ(P-Q)\): the factors are \(D,v-4,v+2,F,v,G,v^2-4v-8,v-6,3v+4\), with total distinct degree at most fifteen.

For the full-ring assertion take any \(x\in\mathbb C[v,1/D]\) and put \(X=DGF(1+x)\); its only possible poles are already among the indicated places. Adjoin \(s_i=\sqrt{X-e_i}\) and call the field \(M\), of degree \(m\le8\). Include in \(S\) the fifteen bad finite roots, infinity, and the at most two additional odd places. The extension ramifies only over \(S\): at an ordinary finite place the three integral root differences cannot vanish together in pairs, and the abscissa product has even valuation unless this is a designated odd place. Each difference \(s_i-s_j\) and sum \(s_i+s_j\) is an \(S_M\)-unit, since their product is \(e_j-e_i\) and both are integral outside \(S_M\), the places above \(S\). The function \(u=(s_1-s_2)/(s_1-s_3)\) and \(1-u\) are therefore units. For nonconstant \(u\), the function-field unit equation gives \(h_M(u)\le 2g_M-2+|S_M|\). This follows directly by applying Riemann–Hurwitz to \(u\), since all fibers at \(0,1,\infty\) lie in \(S_M\). Applying tame Riemann–Hurwitz also to \(M/K\) turns the latter expression into \(m(|S|-2)\le16m\). A constant \(u\) has height zero. There is a further saving. The differences \(s_i\pm s_j\) are units even at the additional odd places outside the original sixteen places. At each such ordinary place just one of the three square-root entries has odd valuation; all remaining units are squares in the completed field since its residue is algebraically closed of characteristic zero. Therefore its total ramification contribution over \(K\) is only \(m/2\). For the Riemann–Hurwitz bound with the sixteen original places as allowed unit support we get \(h_M(u)\le m(16-2)+2(m/2)=15m\).

Writing \(w=s_1-s_3\) gives \(w^2=(P-uQ)/(u(1-u))\), \(2s_1=w+Q/w\), and therefore
\[
 \frac{4X}{Q}=\frac{(\lambda-u^2)^2}{u(1-u)(\lambda-u)} .
\]
The numerator and denominator admit simultaneous bihomogenization of bidegree \((4,2)\) in the projective coordinates for \(u,\lambda\). The pole height inequality gives \(h_K(X)\le 7+4\cdot15+2\cdot6=79\). In general \(h(x)=h(X/(DGF)-1)\le79+8=87\). Consequently \(x=A_{87}/D^{87}\) with \(\deg A_{87}\le261\): both exponents at the roots of \(D\) are at most 87, and the infinity pole order is at most 87. For the original slice with \(\deg A>2\) the height of \(X\) is \(\deg A+6\), as required. Identically zero products give only \(A=-D\), since \(G\) and \(F\) are coprime to \(D\).

## Arbitrary moving poles

For rational \(x=N_0/H_0\) with at most two geometric poles anywhere, include its two poles in \(S\). There are at most eighteen unit-support places and two further half-degree ramification contributions. Thus \(h_M(u)\le17m\), \(h_K(X)\le7+12+4\cdot17=87\), and \(h_K(x)\le95\). Bounds for the finitely many zero-product inputs follow immediately from their individual formulas.

The relatively minimal elliptic surface \(\mathcal E\) of this split model has fundamental line bundle \(\mathcal O(4)\). Its polynomial Weierstrass coefficients have degrees at most \(8,16\) for \(a_2,a_4\), and globally represent the sections of \(\mathcal O(4)^{\otimes 2},\mathcal O(4)^{\otimes4}\). At a finite place a nonminimal integral split model in characteristic zero would have every root difference divisible by the square of a local parameter: complete the square and apply the necessary translation and square scaling to its three integral roots. Here the only common roots of \(P,Q\) are those of \(D\), with multiplicity one. At infinity use \(X'=v^{-8}X,\ Y'=v^{-12}Y\); \(v^{-8}P\) is a unit. The model is therefore minimal at every place. The elliptic fibration has a section and no multiple fibers. Its canonical bundle is \(\pi^*\mathcal O(2)\), giving nonzero regular two-forms on its smooth projective model. See Schütt and Shioda, *Elliptic surfaces*, Theorem 6.8, for the canonical bundle formula.

The preceding height bound makes the set in question constructible in a finite union of spaces of relatively prime pairs of binary forms, modulo common scalars. The denominator has at most two distinct geometric roots, and the squarefree condition is the binary-form square-times-quadratic image described below. An explicit binary product can be obtained by clearing denominators in \((H_0+N_0)(DH_0+GN_0)(D^2H_0+FN_0)/(D^3H_0^3)\); multiply the numerator by \(DH_0\) to preserve its square class, then homogenize to even degree with the correct infinity multiplicity. Resultants exclude common numerator/denominator zeros. Stratification by degrees handles all cancellations and the constant inputs.

If this constructible locus had positive dimension it would contain a curve of distinct input functions. Each associated ordinate equation has a genus-zero normalization over the algebraic closure of its coefficient field: it is a section or a double cover of the projective \(v\)-line with at most two branch points. Over a finite extension of the curve's function field, a component has a rational parameter. This gives a rational map from a ruled surface \(\mathbb P^1\times B\) to \(\mathcal E\). Its image is dense: different abscissa functions give distinct image sections or bisections, since the function \(X\) and the base coordinate \(v\) on such an image recover the marked input. In characteristic zero a dominant rational map of these surfaces pulls a nonzero regular two-form back to a nonzero regular two-form on a smooth projective resolution of the ruled surface. Regular two-forms are birational invariants and the product \(\mathbb P^1\times B\) has none, a contradiction. Thus the constructible set is finite; exact elimination of its finite defining equations is a terminating procedure. This proves effective finiteness without specifying its cardinality.

For recurrence on the original chart at infinitely many rational parameters, the three values \(1+x,1+bx,1+cx\) are integral; primitive rescaling leaves these ratios invariant. Include the ordinate on the graph and normalize its projective closure. Its rational lifts are integral away from a fixed finite set of primes over the affine graph, by integrality in the finite normalization. Siegel's theorem forces genus zero and at most two punctures, so \(x\) has at most two poles and its square-root cover has at most two branch points. The zero-input constant is handled directly. This argument allows the Pell variable and its ordinate to be nonintegral.

## Finiteness and denominator support

The three pairwise intersections of the \(f_i\) lie over roots of the fixed polynomials \(D(D-G),D(D^2-F),D^2(DG-F)\), by subtracting scalar multiples. In characteristic zero the four roots of \(F\) are distinct and avoid these intersection sets and \(G\). The same is true in every characteristic away from \(2,3,5,23\). Indeed \(D^2-F=-4vG\), \(D-G=-6(v-4)(v+2)\), and \(F(4)=1536,\ F(-2)=384\). At a repeated root of \(F\), its derivative \(4v(v^2+38)\) would require \(64=0\) or \(1380=0\). The requisite gcds with \(D,G\) follow from the two displayed identities and \(D(0)=8,D(4)=32,D(-2)=-16\).

Consider a discrete valuation on the coefficient field at which \(A=\pi^{-k}B\), \(k>0\), with \(B\) integral and nonzero reduction. In the residue disk at any one of the four roots of \(F\), let \(j\) be the multiplicity of \(\bar B\) at that root. The three scaled factors have reduced multiplicities \(j,j,j+1\). These are their actual total multiplicities in that disk over an algebraic closure, by factorization over a henselian ring or the Newton polygon. The three factors share no actual point there: all their common-root resultant supports are disjoint from that disk. Hence at least one odd root occurs there, and at least four globally. Working at rational primes proves the asserted denominator support for all degrees.

In the full ring apply the same argument to the single fixed representation \(x=A_{87}/D^{87}\). The numerators are \(D^{87}+A_{87},D^{88}+GA_{87},D^{89}+FA_{87}\), with common product denominator \(D^{264}\). At the four \(F\)-roots, \(D\) is a unit and the pairwise intersection sets are unchanged outside \(D\). Thus the degeneration argument and rational denominator support apply to \(A_{87}\) as well.

For fixed degree, the condition on a binary form of the appropriate fixed even degree is a closed algebraic condition: it is the affine cone on the projective image of \((U,V)\mapsto U^2V\), with \(V\) binary quadratic. Homogenize the product, inserting the required factor at infinity; its coefficient pullback is a closed affine locus including the zero product. A positive-dimensional component would contain an affine curve with a nonconstant coefficient. At a pole on the smooth projective normalization of that curve, the preceding discrete-valuation argument over residue field \(\mathbb C\) contradicts the two-branch property of the generic numerator. Thus the locus is zero-dimensional. Its defining coefficient equations and the degree cap give a terminating exact elimination procedure. This argument proves finiteness in all degrees; the explicit list above is the computed low-degree portion.

## Finite reduction and lifting through degree five

At 29 all coefficients are integral by the denominator theorem. After reduction the number of geometric odd roots in separate residue disks cannot exceed that of the original form. For degrees at most two the \(29^3\) residue polynomials leave precisely the six displayed reductions. For nonzero leading coefficient at degree 3,4,5 the checker gets zero. It enumerates \(f_1=a T U^2 V_0\), where \(T\) is a squarefree divisor of the finite intersection support \(S_1=D(D-G)(D^2-F)\). The monic squarefree \(V_0\) is coprime to this support and has degree at most \(2-(\deg A\bmod2)\). Every odd root counted by \(V_0\) already consumes an allowed branch since it is unshared. The identical bound on \(f_2\) outside its intersection support then prunes the candidates before a direct squarefree-part calculation on all three factors. After \(T,U,V_0,a\) are chosen the numerator is \(f_1-D\). The exact candidate counts are 31,360, 903,140, and 919,828 respectively.

For a distinct lift of a nonconstant displayed numerator write \(A=A_0+29^kB\), \(k>0\), with \(B\) primitive at 29. At a base point where two distinct simple factors cross, the two roots become distinct if \(\bar B\) is nonzero there. The fixed common-root resultants above have a single simple support point in the pertinent disk, and changing \(A\) changes a unit multiple of its value there. At a double zero of one factor with the other two units, a nonzero \(\bar B\) gives a constant perturbation of valuation \(k\) times a unit. The one-slope polygon has separable residual binomial in characteristic 29, hence its two geometric roots are simple. Both types of active point therefore cost two odd roots. The checker verifies the following simple support data; all six points on each row are distinct at 29, and the original single-factor multipliers \(1,G,F\) are units at the corresponding double points.

| \(A_0\) | Finite crossings | Finite single-factor double zeros | Infinity |
|---|---|---|---|
| \(v^2-6v-8\) | \(v(3v^4-26v^3+8v^2+208v+192)=0\) | none | crossing |
| \(3v^2-14v-24\) | \((v^2-2v-8)(v^2-4v-8)=0\) | \(v^2+6v-8=0\) | ordinary |
| \(v^2+2v-56\) | \(v=4,6\) | \(v=-4\) and \(v^2-v+4=0\) | crossing |
| \(7v^2+2v-8\) | \(v=-2,0,-4/3\) | \(v=2\) and \(v^2+2v+16=0\) | ordinary |

In degrees at most two a nonzero \(\bar B\) misses at least four of the six support points, counting infinity projectively. In degree \(m>2\), put \(e=m-2\). At infinity, homogenization of the three factors has reduced local degrees \((e,e,e)\) on an ordinary row, and \((e+1,e,e+1)\) on a crossing row. The actual factors share no zero in this disk: their common roots come from the fixed pair resultants, which have no finite roots specializing to infinity at 29, and their leading coefficients are all nonzero in characteristic zero. If \(\bar B\) has degree \(m\), all three clusters at infinity have unit first perturbations and split into simple roots of their respective degrees by the same Newton polygon. Their degrees are positive and below 29. If \(\deg\bar B<m\), its degree is at most \(m-1\). On a crossing row, local parity in these three clusters, plus the ordinary branch at infinity when \(m\) is odd, already forces two odd roots. All five finite support points would have to be zeros of \(\bar B\), impossible for \(m\le5\). On an ordinary row odd \(m\) forces four at infinity; for even \(m\le4\), \(\bar B\) misses at least three of the six finite points.

At the reduction \(A_0=0\) the two roots of \(D\) each have factor multiplicities \((1,2,3)\). If \(D\nmid A\), there is no actual common root at either disk, since \(D\) is irreducible over \(\mathbb Q\) and the fixed remaining supports avoid these disks. This costs at least two odd roots per disk. If \(A=DC\) with \(D\nmid C\), the product becomes \((1+C)D^3(D+GC)(D^2+FC)\); at each disk the root of \(D\) and the root of \(D+GC\) are distinct odd contributions. The latter cannot meet \(D^2+FC\) there by the fixed difference \(D(F-DG)\). If \(A=D^2C\) with \(D\nmid C\), the ordinate square class is that of \(D(1+DC)(1+GC)(D+FC)\); again \(D,D+FC\) supply two distinct odd contributions per disk. Nonzero divisibility by \(D^3\) requires degree at least six.

Finally reduce at \(A_0=-D\). After removing its constant content the nonzero product reduces, up to a square in the coordinate \(v\), to \(\bar B(D-G)(D^2-F)\). The last two factors have five distinct finite roots at 29, so at least \(5-\deg\bar B\) finite disks contribute. For degrees at most two this already suffices. For \(m=3,4,5\), the second and third factors have reduced local degrees \(e,e+1\) at infinity, and the first reduces there as the homogenization of \(B\) after normalization. All three true factors are disjoint in the infinity disk by the same fixed-resultant argument. If \(\deg\bar B=m\), the second and third split at infinity into \(2e+1\ge3\) simple roots. Otherwise one of these two clusters contributes an odd root, and the literal infinity also contributes for odd \(m\). Combining these with the \(5-(m-1)\) finite contributions gives at least three throughout the range. This proves local rigidity in every residue case.

Run the adjacent verifier to reproduce the support checks, residue enumerations, and the polynomial identities for the five nonzero squares.


## A second, independent finite-field result through degree 77

In characteristic 7 the verifier excludes every genuinely degree-\(3,\ldots,77\) polynomial \(A\). This proves that every possible characteristic-zero rational exception has all its coefficients above degree two divisible by 7 in the local ring. It gives a necessary condition; the rational classification through degree five above also handled coefficients whose degrees fall on reduction.

For \(d=\deg A\ge3\), write \(D+A=a d_1U^2\), \(D^2+GA=5a d_2V^2\) with all \(d_i,U,V\) monic and \(d_i\) squarefree. The residual factors of \(d_1,d_2\) outside their own fixed intersection supports are disjoint and have total degree at most \(2-(d\bmod2)\). The main enumerator takes every subset of the irreducible fixed factors and every monic residual of degree at most two. The necessary norm condition is
\[
 Gd_1U^2-5d_2V^2=N/a,\qquad N=D(G-D).
\]
The fixed \(N\) is squarefree at 7, so \(U,V\) are coprime. The local character tests in the code substitute at primes dividing \(N,G,d_1,d_2\); the unknown constant has one of the two rational-residue-field square classes. This leaves 3,372 of 38,400 supports.

Put \(\xi=\sqrt{Gd_1/(5d_2)}\) with monic Laurent leading term. Degree parity fixes this branch. Write \(u=\deg U,\ v=\deg V,\ g_i=\deg d_i,\ C=3-(g_1+g_2)/2\). Then \(\deg(V-\xi U)=C-u\), since the complementary sum has degree \(v\). Choose the convergent \(P_i/Q_i\) with \(\deg Q_i\le u<\deg Q_{i+1}\). Use infinity for the next denominator at a terminal rational convergent. The two successive convergents form a unimodular basis. Thus
\[
 (V,U)=A'(P_i,Q_i)+B'(P_{i-1},Q_{i-1}).
\]
With \(j=u-\deg Q_i\), the determinant identity gives \(\deg B'\le C-j\) since \(\deg(U(\xi Q_i-P_i))<0\). If \(B'=0\), primitivity gives the monic convergent itself. Otherwise enumerate \(0\le j\le C\), all such \(B'\), and all monic degree-\(j\) polynomial choices to multiply \(Q_i/\operatorname{lc}Q_i\), subtracting the polynomial quotient of \(B'Q_{i-1}/Q_i\) from \(A'\). These are all possible monic \(U\). The quadratic continued fraction is generated directly by polynomial Euclidean divisions with an exact discriminant-square check. The closing identity first tests \(N/a\) including its constant and then restores \(A=a d_1U^2-D\) to the original three factors.

Through degree 77 there are 6,853 candidate pairs satisfying the norm shape and no admissible full product. An independent unrestricted enumeration of all 117,306 polynomials of exact degrees three through five over \(\mathbb F_7\) gives 167 norm candidates after the same necessary supports, exactly the continued-fraction count for this smaller range.

Schütt and Shioda, [Elliptic surfaces, Theorem 6.8](https://arxiv.org/abs/0907.0298).
