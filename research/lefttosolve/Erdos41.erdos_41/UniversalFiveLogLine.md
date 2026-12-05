# An inclusion-minimal five-site obstruction over every field

Let S={0,1,4,14,33}. For every extension of fields K/k and x∈K, the six-site conclusion of [UniversalLogLineDecoder.md](UniversalLogLineDecoder.md) already holds for the five exponents in S. If their powers x^s lie on an affine k-line, then x∈k. More precisely, the four data 1, R₄(x), R₁₄(x), R₃₃(x) generate a field containing x over the prime field, where R_j=1+X+⋯+X^(j−1). Every proper subset of S has a counterexample with four distinct powers on an affine line in a quadratic extension. The five sites have all 35 unordered triple sums distinct.

## A field calculation with one exceptional prime

Put T=X³+X²+X. Each of U=R₁₄(X), V=R₃₃(X), U², V² has an expression W=a+bX+cX² over ℤ[T], obtained by X³=T−X−X². For two such W_i,W_j put Δ(W_i,W_j)=b_i c_j−b_j c_i. Always

    Δ(W_i,W_j) X = c_j(W_i−a_i) − c_i(W_j−a_j).

Fix an x with R₄(x),U(x),V(x)∈k. Then t=T(x)∈k, and all coefficient vectors and all four W-values belong to k upon evaluation at t. If at least one of F=Δ(U,U²), G=Δ(U,V), H=Δ(V,V²) is nonzero there, the displayed equation puts x in k directly.

Suppose F(t)=G(t)=H(t)=0. The polynomial F is monic of degree 12. The determinants of multiplication by G and H on ℤ[T]/F are

    653974158918257793357237621,
    77742000173367124007181343642267984104009274641031840278614154467685294042772261.

Each determinant is in the ideal of F and the corresponding multiplier. This follows by applying the matrix adjugate to the coordinate vector of 1. Their gcd is p³ for the prime p=10716061, so the field must have characteristic p. In ℱ_p[T] the monic gcd of F,G is

    J(T) = T³ + 5971505 T² + 5980963 T + 9669951.

In particular J(t)=0. Modulo p and J, the monic cubic Z³+Z²+Z−T splits as (Z−u₁)(Z−u₂)(Z−u₃), with all of its roots polynomial in T:

    u₁ =  978300 + 7676948 T + 6304261 T²,
    u₂ =  846598 + 7725561 T + 8319461 T²,
    u₃ = 8891162 + 6029613 T + 6808400 T².

Substituting t shows the three possible roots all belong to k. Since x³+x²+x=t, we have x∈k. The proof covers finite or infinite and separable or inseparable extensions. For the affine-line application, either x=1 or the line through 1,x has slopes in k.

As a consequence, any integrally closed domain A within a domain extension B recovers x∈B whenever it contains these three slopes. Apply the field theorem to Frac(B)/Frac(A), then use the monic cubic with t∈A to obtain x∈A.

## Sharp distinction from the integral formula

The ring ℤ[R₄,R₁₄,R₃₃] is a proper subring of ℤ[X], although its values generate x over fields in the preceding sense. In ℱ_p[T]/J the first two displayed roots are different and have identical values under R₄,R₁₄,R₃₃. These identities follow by direct polynomial reduction. In fact u₁−u₂ is coprime to J, so the same pair gives unequal roots with identical slopes in the field obtained by reducing modulo any irreducible factor of J. Therefore no one polynomial in these three slopes can recover X in all rings or decide between these two field elements from the slope values alone.

All four generators in the six-site integral decoder are indispensable. For removal of R₄, evaluating at 2 and 11 in ℱ₄₁ gives the same three remaining slopes. For removal of R₁₄ use 2 and 4 in ℱ₇. For removal of R₃₃ use 2 and 7 in ℱ₁₁. The exceptional quadratic-polynomial pair above handles removal of R₅₄.

## Explicit witnesses after deleting any site

In each row below let x be the residue class of Z modulo the irreducible quadratic Z²−sZ+v over ℱ_p. The four site powers are distinct and collinear in the basis (1,x).

| Deleted exponent | p | s | v |
|---|---:|---:|---:|
| 0 | 11 | 9 | 5 |
| 1 | 19 | 16 | 8 |
| 4 | 23 | 13 | 3 |
| 14 | 5 | 3 | 3 |
| 33 | 17 | 5 | 14 |

For example the last row gives powers (1,0),(0,1),(16,2),(11,7) over ℱ₁₇, all on the line with coordinate sum one. This proves inclusion-minimality of this obstruction. It leaves open whether a different four-site B₃ row can exclude affine power lines in all extension degrees.

The [exact verifier](verify_five_log_line.mjs) reconstructs the three minors, both integer determinants, the modular gcd, all three cubic coefficients, the omitted-site examples, and the 35 triple sums. The [native receipt](receipts/universal-five-log-line.json) records its output. Run `node verify_five_log_line.mjs` from the problem folder. These restricted theorems place no assumption on how a general infinite B₃ set must be built.
