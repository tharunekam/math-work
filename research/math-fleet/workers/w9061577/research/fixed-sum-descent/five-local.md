# Five further complete fixed-sum exclusions for 8782

The exact pair sums are j=−24, −43, −29, 38 and 54. In each case native PARI `ell2cover(E_j)` returned one basis quartic. The neutral class contains no source point, by the universal rational nonhalving theorem in `Universal.lean` (kernel receipt 16a1ae39966f1fed48926e86fe43d8644c4c7ee3). This file excludes the only nonneutral class. The global input, needed before interpreting the local obstacles as complete fixed-sum exclusions, is the PARI 2-Selmer basis and its exact elliptic abscissa chart. An empty list of roots of the original cubic modulo a small modulus is not being assumed.

The full input forms, the five exact abscissa numerators G, their common-scale constants, the finite row counts, and the two polynomial covariant checks are in `five-local.json`. Run `node five-local.mjs` and compare its output byte for byte with that receipt. For independent global reproduction use, for each j,
`a=-36*j^2; b=216*j^3*(210768-2*j^3+2*j); C=ell2cover(ellinit([a,b])); [#C,w77QuarticData(C[1])[1..3]]`, after reading the worker's `fixed-thue.gp`. An equivalent transformed basis must be compared by its actual chart or by an exact equivalence transformation, since quartic coefficients depend on reduction choices.

In primitive homogeneous integers (s,t) a rational point on the respective 2-cover has y²=F(s,t), and its elliptic abscissa satisfies X=G(s,t)/F(s,t). Values F=0 map to the identity and cannot give a finite source. Coefficients in the receipt are in order s⁴,s³t,s²t²,st³,t⁴. The source requires X=−6jz with odd integer z. The zero numerator/denominator projective ambiguity is absent: the Hessian identity and the independent Bézout checks for the abscissa are those of the standard separable quartic model.

| j | local obstruction | primitive coefficient test |
|---:|---|---|
| −24 | 2 | Divide G+6jzF by 16 and reduce modulo 8. |
| −29 | 2 | Reduce G+6jzF directly modulo 8. |
| 38 | 2 | Divide G+6jzF by 4 and reduce modulo 8. |
| 54 | 2 | Divide G+6jzF by 4 and reduce modulo 8. |
| −43 | 43 | F=43f, G=43²g; f and g have no common projective zero modulo 43. |

For each dyadic case all 48 ordered primitive pairs modulo 8 (at least one entry odd) and all four odd z residues are included. None gives zero. For −24 the valuations also show v₂(X)≥6 wherever X is finite, while the source requires 4. For 38 and 54 the corresponding bound is ≥4 against an exact required value of 2. At −29 the abscissa is always nonintegral at 2. For −43 the equality y²=43f forces 43|f; the source abscissa gives g=6zf, hence also 43|g. In the affine chart t=1 the only roots of f are s=33 and 38, with corresponding g residues 35 and 31. At (1,0), f is nonzero modulo 43. These 44 projective classes exhaust all nonzero pairs up to scaling.

The abscissa Hessian scaling is independently checked. In the cubic algebra with θ³=−aθ−b, set H=G−BFθ. Writing α for its leading coefficient, the verifier proves that H/α is the square of a monic quadratic by coefficient identities, and it checks that Norm(α/B) is a rational square. The binary quartic invariants I and J used to choose the scaling are checked against the exact E_j invariants. Native `w77QuarticData` additionally recovers the actual chart directly from PARI's returned coordinate function.

From the previous fourteen unresolved/missing-component pair sums, −6,6,18,24 had already been excluded. These five new closures leave exactly −64, −54, −27, 19 and 43 at this checkpoint. At j=19 the two residual values after local filtering are 361 and 12996; its continued-fraction exclusion through denominator 10^1500 is independent of the global Thue job.
