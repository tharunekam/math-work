# Uniformity in every sufficiently large even dimension for a fixed exponent

Let `D(X)=(X+1)^d+X^d` over the binary prime field, with odd `d≥3`. Its degree is `d−1`. Define `Δ(n,d)` as the differential uniformity of the power function on the field of `2^n` elements. Every nonzero direction has the same distribution of fibre sizes as direction one.

## A specialization test

Let `E` be the splitting field of `D(X)−t` over the rational function field `F₂(t)`, and let `F_{2^c}` be its full constant field. The derivative of `D` is nonzero, so this is a finite separable function field.

1. The polynomial `D(X)` has all its `d−1` distinct roots in `F_{2^o}`, where `o=ord_d(2)`. They are `1/(ζ−1)` for nonidentity `d`th roots of unity `ζ`. Hence `c|o`.
2. Take a monic irreducible `h(T)` over `F₂` of degree `e` for which `h(D(X))` is squarefree. Write `ν_i` for the number of its irreducible factors of degree `i`. All these degrees are multiples of `e`. Let `s=lcm{i:ν_i>0}`. All `d−1` roots over any chosen root `b` of `h` are distinct and lie in `F_{2^s}`. Hence `c|s`. Multiple such tests give the explicit upper divisor `c|G=gcd(o,s₁,…,sᵤ)`.
3. For any squarefree test `h(D)` as above, select any nonempty subset `I` of its factor degrees. Write `L=lcm(I)` and `k=Σ_{i∈I}(i/e)ν_i`. For every sufficiently large `n` divisible by `gcd(G,L)`, the inequality `Δ(n,d)≥k` holds. In particular, selecting all `i` with `gcd(i,G)|2` applies in every sufficiently large even dimension. When `G|2`, the entire fibre splits in every sufficiently large even dimension for some output, and `Δ(n,d)=d−1`.

To see the constant-field assertions, embed `F₂(t)` in `F_{2^s}((u))` by sending `t` to `b+u`. Each simple root of `D(X)−b` in the coefficient field lifts by Hensel's lemma to a root of `D(X)−(b+u)` in formal power series. The algebraic closure of `F₂` inside this Laurent series field is the coefficient field. Indeed a nonzero finite order element has valuation zero; after division by its constant term, a nonconstant principal unit cannot be a root of unity of odd order. This proves steps 1 and 2.

For step 3, an irreducible factor of degree `i` has `i/e` roots over the particular output `b`, since Frobenius acts transitively on the `e` choices for that output. All selected roots lie in `F_{2^L}`. Adjoining their distinct Hensel lifts to `F₂(t)` gives a finite separable function field `M` inside `F_{2^L}((u))`. It is isomorphic to a subfield of `E`, by uniqueness of the splitting field in an algebraic closure. Thus the degree `c'` of its full constant field divides both `c` and `L`, and in particular divides `gcd(G,L)`.

The smooth projective model of `M` over its full constant field is geometrically integral. Exclude the finitely many poles of `t` and of the selected roots and the zeros of each difference of distinct selected roots. For `c'|n`, Hasse–Weil gives at least `2^n+1−2g·2^{n/2}` rational points on this curve, with `g` its genus. For sufficiently large such `n`, a rational point remains outside the excluded finite set. Evaluating the functions there gives one output and at least `k` distinct inputs in `F_{2^n}`.

## Checked finite range

The table `partial-root-bounds-255.json` contains 83 odd exponents in `[7,255]` coprime to 3. For 79 of them, the six-root lower bound holds in every sufficiently large even dimension. For 67, the lower bound equals the polynomial degree `d−1`. The four exceptions to the six-root conclusion in this interval are 13, 17, 65 and 241. The generator enumerates degree-at-most-five tests. A separate verifier checks exact factor counts by Möbius subtraction of the degrees of `gcd(h(D), X^(2^j)−X)`, independently of the generator's distinct-degree factorization and without choosing any field model.

For example, `d=37` has `o=36`. Two squarefree tests have factor-degree least common multiples 24 and 352, giving `G=4`. For `h=T^5+T^4+T^3+T^2+1`, the chosen factor degrees are 5 (twice), 10 (once), 45 (twice) and 50 (once). Their least common multiple is 450. They yield `(10+10+90+50)/5=32` inputs for every sufficiently large even dimension. Similarly the table gives at least 92 inputs for `d=101` and 110 for `d=115`.

For a fixed positive exponent at most 255, the only odd cores allowing four-uniform permutations in infinitely many even dimensions are 5, 13, 17, 65 and 241. Multiplication of the exponent by a power of two postcomposes the map with a field automorphism. Odd cores divisible by 3 are ineligible in even dimensions, and odd core 1 is linear. The five listed exponents are Gold or Kasami and the usual positive classification applies, for example along `n≡2 (mod 24)`. The threshold for each excluded core is qualitative in this test.

Aubry, Herbaut and Voloch applied regular splitting fields and point-counting/Chebotarev estimates to prove eventual maximal differential uniformity for families of polynomial degrees, including many monomials covered by the table. Their methods and intersecting cases precede this computation. Here the upper bound on the constant field is obtained directly from finitely many specializations, and the field generated by a selected set of roots handles the partial bounds. [Acta Arithmetica 188 (2019), 345–366](https://doi.org/10.4064/aa170806-11-7) · [arXiv:1708.01940](https://arxiv.org/abs/1708.01940).

## Explicit six-root cutoff

Suppose the test above gives at least six roots over one specialization field. Every root is paired with its translate by one, since `D(X+1)=D(X)`. Pick representatives of three different pairs in that field. Hensel lift these representatives and form their function field as above. Put `T=d−3`. Division by both trivial linear factors gives
```
Q(A,B) = (D(B)−D(A))/((B−A)(B−A−1)).
```
This is a polynomial of total degree `T`, monic of degree `T` in `B`. The three chosen representatives give a component of the affine intersection `Q(x₁,x₂)=Q(x₁,x₃)=0`. Over the algebraic closure, its projective closure has degree at most `T²`.

For the genus bound, consider the *entire* projective intersection of the two homogenized degree-`T` equations in projective three-space over the algebraic closure. On the affine chart its coordinate ring is finite free over the polynomial ring in `x₁`, since each equation is monic and uses a different extra variable. Over the rational function field in `x₁`, the two algebras are finite separable, because `D(B)−D(x₁)` is separable. Their tensor product is reduced. Freeness then shows that the affine ring is reduced. At infinity, `x₁=0` would imply `x₂=x₃=0` by monicity and homogeneity. With `x₁≠0`, each of the other two projective coordinate ratios has only finitely many possibilities. Thus there are no components at infinity, the intersection is a proper complete intersection of two hypersurfaces, and every component meets the reduced affine chart. A complete intersection has no embedded associated components, so the entire projective curve is reduced.

The Koszul resolution for the two degree-`T` equations gives `H⁰(O)=k` and arithmetic genus `1+T²(T−2)`. Indeed its Hilbert polynomial is the alternating sum of the degree-three binomials at twists `j,j−T,j−T,j−2T`. For a reduced connected projective curve, the genus of the normalization of each component is at most this arithmetic genus: in the normalization sequence the sum of the local delta invariants is at least the number of components minus one. Thus the selected geometric component has degree `δ≤T²` and smooth genus `g≤1+T²(T−2)`.

On its normalization exclude the hyperplane at infinity and the two hyperplanes `xᵢ−xⱼ=0,1` for each of three index pairs. None contains the selected component, and their pullbacks have degree `δ` apiece. At most `7δ` geometric points are lost. It suffices by Hasse–Weil that
```
2^(n/2) ≥ 2(1+T²(T−2)) + 7 = 2T²(T−2)+9.
```
Indeed the point bound minus the exceptional points is at least `7(2^(n/2)−δ)+1>0` for `T≥4`. This is an elementary integer check for even `n`; it gives `n≥44` uniformly for the covered cores at most 127, `n≥50` up to 255 and `n≥62` up to 1023. The exact per-core cutoff is twice the least `m` with `2^m≥2(d−3)²(d−5)+9`.

## Complete bounded-core extension through 1023

The second table `fixed-cores-257-1023.json` adds the 256 odd nonmultiples of three from 257 through 1021. Its generator stops once any six-root certificate is obtained. The independent Frobenius-gcd verifier recomputes every reported factor count. Across the complete range `7≤d≤1023`, 334 of 339 cores give at least six in every even dimension at or above their tabulated cutoff, uniformly from `n=62`. At least 115 give eventual maximal uniformity `d−1`. The only five cores outside the six-root conclusion are 13, 17, 65, 241 and 257. Including 5 gives six Gold/Kasami cores, all realized along `n≡2 mod 24`. Together with their Frobenius powers these represent exactly 30 of the 682 positive exponents at most 1023 not divisible by three. These 30 and only these 30 give four-uniform permutations in infinitely many even dimensions.

The fixed-core exclusion has an invariant formulation. For even `n≥62`, a four-uniform permutation whose exponent or inverse exponent has all its nonzero bits in a cyclic interval of length ten belongs to the standard families. Rotate into `[1,1023]` and remove powers of two. For the remaining Gold cores 5, 17, 65 and 257 the standard kernel formula gives uniformity `2^gcd(k,n)` for the Gold parameter `k`. The Kasami cores 13 and 241 are standard when `n≡2 mod 4`. For `4|n`, the restriction of `x^241` to the four-dimensional subfield is the identity. For `d=13`, the complete-splitting bound is `c|4` since `o=12` and the quadratic-output test has splitting degree 20. Apply the six-root cutoff to three pairs from its simple output-zero specialization over degree 12. Thus every `4|n` with `n≥22` has at least six. Inversion of the permutation exchanges inputs and outputs in the difference-count table, preserving uniformity.

The CSV `fixed-core-cutoffs.csv` gives the explicit even cutoff for each excluded core. Its lower-bound column records the full *eventual* lower bound; the *explicit* cutoff certifies six.
