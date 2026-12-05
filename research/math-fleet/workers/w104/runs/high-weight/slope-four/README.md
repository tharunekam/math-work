# The inverse-base torus slope four

Put Q=2^m, K=GF(Q), and L=GF(Q²). Among exponents with base residue −1 modulo Q−1, consider torus residue ±4 modulo Q+1. The corresponding permutation has differential uniformity at least six for every m≥4. For m=2 and 3 the uniformity is exactly four. In particular this removes both reciprocal Frobenius classes of this power in every eligible degree. For odd m or m≡2 mod 4, starting at m=5, the proof produces an output outside K.

W23 previously proved the slope-four exclusion for every half-degree m≥6. This independent argument covers the two additional half-degrees m=4 and m=5, gives a second certificate set and descent, and verifies four algebraic identities in Lean. [W23 slope-four proof](../../../../w23/runs/20261204-a401119/inverse-index/SLOPE-FOUR-ALL.md)

## A fixed rational map

Frobenius rotation and relative conjugation preserve differential uniformity. Twice the exponent, with the torus sign chosen negative, has residues −2 and −8. It is represented by 3Q−5. More generally, for torus slope s=2^j with j≥1, the rotated representative is (s−1)Q−(s+1). At u=x, v=x^Q its value is v^(s−1)/u^(s+1) wherever x≠0. All the certificates below concern difference one.

Choose ω²+ω=η for η∈K of absolute trace one. Write x=A+Tω. Then v=x^Q=A+T(ω+1). On the open set where u,v avoid 0 and 1, the two coordinates of the derivative for s=4 are H(u,v)=v³/u⁵+(v+1)³/(u+1)⁵ and H(v,u). Impose the conjugate output values b=r+ω and b+1. Expansion in the two-dimensional model gives two scalar equations over the constant field of the chosen model. Over its splitting field, (A,T) ↔ (u,v) is an invertible linear change of variables.

For every dyadic slope s, the single-input tangent matrix is the column (v^(s−1)/u^(s+1),u^(s−1)/v^(s+1)) times the row (1/u,1/v), since s−1 and s+1 are odd. The derivative tangent matrix is the sum of two such rank-one matrices at (u,v) and (u+1,v+1). Its determinant is the product of the two column and row determinants. After taking common denominators their numerators are (v(u+1))^(2s)+(u(v+1))^(2s)=(u+v)^(2s) and v(u+1)+u(v+1)=u+v. Thus the Jacobian is

    (u+v)^(2s+1) / (u v (u+1)(v+1))^(s+2).

Every nonzero relative-trace input away from the poles is smooth. The accompanying Lean module checks the characteristic-two numerator for s=4, the rank-one determinant identity and the cleared Jacobian numerator T^9.

## Descent from witnesses in two degree-43 extensions

Set z=u²+u and T=u+v. For slope four, clearing the input-pair denominator gives the equation

    f(z) = b z⁵ + z³ + T(z³+z²) + T²z + T³(z²+z+1) = 0.

The conjugate equation is obtained by replacing b by b+1 and z by z+T²+T. These formulas follow by binomial expansion or the checked numerator lemma. For the indeterminate b the z-resultant of these two degree-five polynomials has lowest T-power 9 and highest T-power 50. On T≠0 this gives a degree-41 equation for T whose coefficients are in GF(2)[b²+b]. A standalone program expands the 10×10 Sylvester determinant by its defining permutation sum in characteristic two and checks every coefficient against the recorded polynomial. A separate SymPy calculation reproduces that polynomial.

For each of three input pairs, T therefore belongs to the splitting field of a polynomial of degree 41 over the split rational function field in r. Given T, z satisfies the displayed quintic. Given z and T, lifting A requires only a quadratic. Composites and normal closures of these splitting fields have group order with all prime factors at most 41. The change of constants needed to split ω has degree two and introduces no larger prime. These bounds apply to all dominating components on the open set, including their finite fields of constants.

In odd m use the model η=1 over GF(2). In m=2l with l odd use a fixed model over GF(4) with η of absolute trace one in GF(4). It remains trace one after extension of odd degree. The rows at m=43 and m=86 give three distinct, nonzero input traces at an output of trace one in the corresponding degree-43 constant-field extensions. A different trace-one η in a certificate changes ω by an element of K solving a binary Artin–Schreier equation; this changes only the real coordinate of the line and preserves the three traces.

Take three copies of the derivative equations over their common output parameter r. The six input-coordinate partials form three invertible two-by-two blocks at the displayed witnesses. Each witness is a smooth point on a unique curve component, and its projection to r is étale there. The degree of the finite constants of this component divides 43 because it has a smooth point over that extension. Its degree also divides the order of the preceding splitting-field tower. Thus the component has the chosen ground field as its full constants. The field is perfect, so the component is geometrically integral.

The six cleared equations have total degrees at most 11, including the parameter r. Affine Bézout bounds the degree of the component by D=11⁶. Projection to a plane bounds the genus of its smooth projective normalization by (D−1)(D−2)/2. Remove the infinity hyperplane, all three T_i=0, and the three pairwise equalities T_i=T_j. Each has pullback degree at most D and avoids the chosen smooth point. The cleared equations produce no poles on the remaining finite-field points: at u=0 or 1 the numerator requires v=0 or 1 respectively, forcing T=0, and the same holds after interchanging u and v. By Hasse–Weil at least Q+1−(D−1)(D−2)√Q−7D points remain. This is positive when m≥84. Each gives three distinct input pairs with non-real common output.

## Small half-degrees and the other even half-degrees

When m is divisible by four, the exact [real-output mass formula](../even-slopes/REAL-OUTPUT-MASS.md) gives (1+gcd(5,Q−1))Q=6Q inputs with real derivative output. The power is a permutation so output zero is unoccupied. An even fibre has at least eight inputs by averaging over Q−1 nonzero outputs.

For the two other dyadic layers, each stored six-input obstruction at half-degree e persists when e divides m with m/e odd, because 2^m≡2^e modulo 2^(2e)−1. A non-real output also remains non-real. The 35-row table includes the two large descent witnesses. Its divisibility coverage accounts for every smaller m≥4 outside the real-mass case. Exhaustive direct counts give four at m=2,3.

Run `python check-resultant.py` and `python verify.py` in this directory. Both checks use the standard library. Four selected algebraic identities compiled under Lean 4.33.1; the genus bound, descent, and full inequality above are an ordinary mathematical proof.

[Witnesses](witnesses.csv) · [Independent finite replay](replay.txt) · [Resultant replay](resultant-replay.txt) · [Lean identities](SlopeFourDerivative.lean) · [Lean axiom output](lean.log)
