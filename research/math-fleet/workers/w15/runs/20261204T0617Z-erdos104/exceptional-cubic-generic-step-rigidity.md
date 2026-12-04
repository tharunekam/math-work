# Generic exceptional smooth cubics and finite exceptional step sets

**Ordinary mathematical deduction with an exact modular certificate, not a proof of Erdős 104.** The exceptional unramified radical case from exceptional-cubic-character-recurrence.md is no longer an obstruction for a Zariski-open set of the nonflex exceptional cubic family and, in particular, for one explicit real cubic with all but finitely many steps. The calculation below certifies nonvanishing of rational functions in characteristic zero; it is not a finite-field analogue of the target theorem. The excluded algebraic parameters and steps, the flex case, and the unrestricted density/metric bridge remain open.

## 1. Normal form

Use dual coordinates [x:y:h] for the line x c_x + y c_y = h, and denote the metric point by O=[0:0:1]. In the exceptional case O belongs to the smooth real cubic, and the isotropic lines through O are tangent at their other points. A homogeneous defining cubic has the form L(x,y) h^2+Q(x,y)h+C(x,y), where L is nonzero by smoothness at O. Rotate the real normal coordinates and rescale the defining polynomial to make L=x. A translation of the primal center coordinates replaces h by h plus a linear form in x,y. It removes the x^2 and xy terms from Q. Write the remaining Q=s y^2. The tangent x=0 has intersection multiplicity two at O if s is nonzero; otherwise O is a flex (smooth irreducibility excludes x as a factor). In the nonflex case a uniform nonzero center dilation and rescaling the defining equation give Q=y^2. These similarities preserve nonvanishing of the metric stress.

Projection from O has degree two. The two isotropic fibers are ramified at their double intersections, so the binary quartic discriminant y^4-4xC is divisible by x^2+y^2. Evaluating at x=0 gives the normal form
```
4 x h^2 + 4 y^2 h
 - a x^3 - b x^2 y - (a+1) x y^2 - b y^3 = 0,
Delta=(x^2+y^2)(a x^2+b x y+y^2).
```
Conversely, the smooth members of this family have the exceptional odd-divisor condition: at each isotropic direction the residual quadratic has a double root, while O is transverse to the two isotropic lines. The case s=0 is not in this normalization and is not claimed here.

## 2. Explicit real exceptional cubic and non-torsion step

Take a=16/3, b=0 and Z=4h-(a+1)x. The point Q=[0:1:0] is a real flex (its tangent is Z=0, which intersects only at Q with multiplicity three). Setting X=-(a-1)^2 x/Z and Y=2(a-1)^2 y/Z gives the Weierstrass equation
```
Y^2 = X^3 - 2(a+1) X^2 + (a-1)^2 X .
```
It is smooth: the three roots of the right side are distinct and the two nonzero roots are nonzero. Take P=(1,8/3), which satisfies the equation. Reduction at the good primes 5 and 7 gives orders 4 and 3, respectively (certificate below). If P were rational torsion, its prime-to-5 part would inject into the reduction of its cyclic subgroup at 5, so its order would not be divisible by 3. But its reduction at 7 has order 3, a contradiction. Thus P has infinite order.

Multiplying chart H=Z coordinates by the fixed nonzero scalar 4(a-1)^2 gives raw dual coordinates
```
N_x=-4X, N_y=2Y, h=(a-1)^2-(a+1)X .
q=N_x^2+N_y^2=4X (X-(a-1))^2 .
```
The even divisor of X (twice the nonzero 2-torsion point minus twice the flex) is also an independent check of the unramified nonsquare radical case. A rational square root of q is not needed in the certificate.

## 3. Nonzero family sums at an exact sample

Use step R=P, starts A=P, B=20P, and the nineteen cells 2<=i+j<=6. In the above Weierstrass group take labels A_i=(1+i)P, B_j=(20+j)P, D_k=-(21+k)P. The companion check-exceptional-cubic-sample.py computes their good reductions modulo the prime 100003. It checks all 105 pairwise normal determinants are nonzero, all nineteen centers are distinct, every concurrency equation holds, and the unscaled concurrency matrix from nonprojective-grid-metric-rigidity.md has rank 18. These nondegeneracies lift to characteristic zero because all chart points and denominators used are defined and nonzero modulo that prime. The first eighteen columns (indices 0..17, in label order A0..A4,B0..B4,D2..D6 with offset then angle per label) are independent. The row-deletion cofactor vector using exactly these columns in the polynomial, denominator-cleared matrix of large-smooth-cubic-grid-rigidity.md is therefore nonzero at this sample. Its unscaled stress weights agree up to a common nonzero scalar with the script's left kernel, normalized at the last cell (4,2). Passing from the chosen scaled raw chart to H=1 only rescales the matrix columns and row weights by nonzero factors and preserves this statement.

For each label the script computes
```
f_l = sqrt(q_l) * sum_e lambda_e alpha_(e,l) |c_e|^2
```
over the finite field, taking one square root of each q_l and explicitly checking its square. The five entries for A are 44745,19284,35721,27876,70789. For B and D the entries and full kernel are recorded in the exact stdout. Every one of the 32 signed sums in **each** family is nonzero modulo 100003.

Here is the characteristic-zero implication, which does not assume the radicals are rational or choose a lift of a complex square root. For any family let A_i be the degree-at-most-132 polynomial coefficients from large-smooth-cubic-grid-rigidity.md, using the fixed 18 columns just identified. Form
```
B_A = product over s_0=+1, s_1,...,s_4 in {+1,-1}
      (sum_i s_i A_i sqrt(q_i)).
```
The product is even in every radical: changing any of the last four signs permutes factors; changing the first negates and permutes all sixteen. It is therefore a polynomial in the raw coordinates after substituting sqrt(q_i)^2=q_i, of degree at most 16*133=2128. Its value modulo 100003 at the exact rational sample is nonzero by the computation: the polynomial cofactor normalization, denominator clearing, and coordinate scalings change every family sum by the same nonzero factor there. Thus the rational value of B_A at this sample is nonzero. The same holds for B and D, though only A is needed below. In particular all five-term signed A-family functions on the elliptic isogeny cover are nonzero meromorphic functions for this cubic and step.

## 4. Finite exceptional step set on the explicit cubic

Fix this real cubic, but now let R vary on its complex elliptic curve. Evaluate B_A along the sample map A=R, B=20R, D_k=-(21+k)R, keeping the fixed columns and chart H=Z. This is a rational function b_A(R). Its value at R=P is nonzero, so it is not identically zero. On the elliptic curve, multiplication by n has degree n^2; the pole divisor of each raw coordinate of nR is bounded by the pullback of the degree-three H divisor. Sum over all fifteen labels; the sum of n^2 for n=1..5,20..24,23..27 is 5620. Thus a common effective pole bound for all raw coordinates has degree 16860. The polynomial b_A has pole degree at most 2128*16860=35878080. Its distinct zeros number at most this value. Exclude also the chart zeros (at most 16860 distinct points). For all R outside a finite set of size at most 35894940, B_A is nonzero at the sample, so no A-family signed sum is identically zero on the two-parameter grid. Even if a special sample is not itself a nondegenerate core, polynomial nonvanishing still implies nonvanishing as a function on the nonempty generic nondegenerate open set, whenever an actual grid exists.

By the distinct-character decomposition of exceptional-cubic-character-recurrence.md every full signed stress function is then nonzero: a vanishing full stress would have vanishing A-character component. That note's pole count now gives at most M=130744320 identically zero sampled fibers and at most M accidental zeros on each remaining sampled fiber, simultaneously for all signs (up to reversal). Hence m>=130744325 forces a window whose stress is nonzero for all signs. Apply the already-established overlapping-core homothety and actual local coincidence argument. For this explicit exceptional cubic and all steps outside the finite exceptional set, **every sufficiently large nondegenerate full group-law grid is locally rigid in the actual fixed metric**. This includes R=P. No assumption of generic metric perturbation is made.

## 5. Generic nonflex exceptional family

The argument also yields a genuine generic result for the two-parameter smooth family of Section 1, not just the sample. In the family choose Q=[0:1:b/4] as group origin. It is a rational section, and the line x=0 cuts out 2O+Q. Accordingly the collinearity condition relative to this origin is A+B+D=K, where K=2O (addition in the Q-origin group). Use the sample map A=R, B=20R, D_k=K-(21+k)R. At b=0, Q is the flex, K=0, and this agrees exactly with Section 2. Relative elliptic addition gives rational label maps over the smooth parameter locus; using a real flex as the original grid origin is equivalent after translation. Use H=4h-(a+1)x and the same fixed columns. The sign product at the sample is a rational function on the total family of steps, nonzero at (a,b,R)=(16/3,0,P).

The smooth plane-cubic family over the smooth parameter locus has geometrically integral fibers and irreducible base; its total space is irreducible. The regular nonzero locus of the sample sign product, excluding chart zeros, is a nonempty open subset of that family. The smooth projection to the parameter base is open. Therefore a nonempty Zariski-open subset of the parameter base has the property that the sample sign product is nonzero somewhere in its step fiber; for each such cubic it is a nonzero rational function of R. In each of these fibers, there are only finitely many steps to exclude. The degree estimate in Section 4 also applies to D labels translated by K, since translation has degree one. For real members and real steps satisfying the stated nondegeneracy hypotheses, the same local rigidity conclusion follows. This is a generic result within the nonflex exceptional family, not a classification of its excluded locus, and not a theorem about every exceptional cubic and step.

## 6. Exact scope and next obligation

This gives a nonzero-stress window for a Zariski-generic exceptional cubic/step pair, with a characteristic-zero certificate and quantitative finite exceptional step set on the explicit cubic. The previous recurrence is only needed on the residual algebraic exceptional locus. The next tasks are to classify zeros of the family sign products there (or prove a different witness works), handle the flex normal form, and establish a genuinely unrestricted density-to-geometry and scale bridge. No full-target Lean proof, official acceptance, or global upper bound is claimed. Independent review of this ordinary-mathematics derivation is pending.
