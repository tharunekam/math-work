# The power map between two field lines

Let k be a finite field of characteristic p and K a finite extension. Let L and W be two-dimensional k-subspaces of K. Suppose the ratio of two independent generators of L has degree at least three over k. For an integer b≥2 write b=p^a m, with p not dividing m. Fix a nonzero scalar z in K. Count distinct projective points [x] of L for which zx^b lies in W.

* If m>1 the count is at most m, for every target W and scalar z.
* If m=1 the count is 0, 1 or |k|+1. The last case occurs exactly when the p^a-Frobenius image of L is z⁻¹W.

In particular the first eight powers of six, from 1 to 279936, cannot all occur as projectively distinct exponents in **any** single power chart of this kind, over any finite field, including after a shift and a nonzero dilation of the exponents. The eight integers do have unique three-term sums with repetitions by base-six expansion.

## The incidence bound

The p^a-Frobenius automorphism of K carries L semilinearly and bijectively onto a plane whose generator ratio again has the original degree over k. Absorb z in the target space. It suffices to count [x] with x^m in W. The case m=1 follows by intersecting vector subspaces.

Write the resulting source as kv+kw and let η=w/v. If there were more than m projective input points, every k-linear form ℓ on K vanishing on W would give a homogeneous binary polynomial ℓ((vX+wY)^m) vanishing on more than m points of the projective line. Such a polynomial is identically zero, including when one of the points is at infinity. The annihilator of W separates points outside W, so **every coefficient** of (vX+wY)^m belongs to W.

Since finite fields are perfect, choose three embeddings σᵢ of K into an algebraic closure of k with mutually distinct σᵢ(η). If all coefficients lie in W, expressing them in a fixed k-basis of W shows that the three polynomials σᵢ(v)^m (X+σᵢ(η)Y)^m span a space of dimension at most two over the algebraic closure. In fact their span has dimension three. After division by the three nonzero scalars, change coordinates so the first two linear forms are U and V. The third is cU+dV with both c,d nonzero, and its m-th power has nonzero mixed coefficient m c^(m−1)d. As m>1, this mixed term appears in neither U^m nor V^m. This contradiction proves the bound.

## Exponent transitions

Fix a nonzero step γ∈K and any integer offset c. Whenever γ^n lies in L and γ^(bn+c) lies in W, its projective input contributes one incidence with z=γ^c. For sets of exponents with mutually distinct projective inputs, there are at most m such transitions if m>1. Unions of r source and s target lines with the stated source degrees give at most rsm transitions by summation.

For exponents e_j=u+t b^j in a common line the next exponent is b e_j+(1−b)u. Thus b+2 consecutive such exponents with distinct projective points force b to be a pure power of the characteristic. With b=6, all other characteristics allow at most six transitions; characteristic 2 allows only three and characteristic 3 only two. This makes the consecutive-prefix exclusion from PowerChartGeometricSpectrum.md effective using a single elementary intersection argument. The stronger sparse-subsequence conclusion in that note uses a separate argument.

The accompanying checker enumerates every translated target line for prime-field cubic extensions, records counts without identifying coinciding output points, and tests both branches. In dimension three these translates give every line, since the projective multiplicative group acts freely on lines (a nontrivial scalar stabilizer would generate a nontrivial subfield stabilizing a two-dimensional space inside a cubic extension).
