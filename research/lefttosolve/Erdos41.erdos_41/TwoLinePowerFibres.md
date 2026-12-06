# Uniform two-line fibres for weighted logarithms

Let k have q elements and characteristic p, let K/k be finite, and let L,W be two-dimensional k-subspaces of K whose respective generator ratios have degree at least three over k. Write [x] for the image of x in G=K*/k*. Fix [z] in G and integers A,B>0. Write A=p^u a, B=p^v b with a,b prime to p. Count ordered pairs of projective points of L and W. Then

| Equation | Bound or description |
|---|---|
| [x]^A [y]^B = [z] | At most 2ab pairs. |
| [x]^A = [z][y]^B with a≠b | At most ab pairs. |
| [x]^A = [z][y]^B with a=b | Put L′=L^(p^u), W′=W^(p^v). There is one projective intersection L′∩rW′ for each scalar class [r]^a=[z]. Each gives 0, 1, or q+1 pairs. At most one gives q+1. |

In the last row there are at most gcd(a,|G|) roots [r]. Thus there are at most that many pairs unless a scalar times a Frobenius image of one whole line equals the other Frobenius image.

## Reduction to two binomials

Frobenius acts semilinearly and bijectively on projective lines; the degrees of the two ratios are preserved. Replace the two lines by their stated Frobenius images to reduce the exponents to a,b.

Use the embeddings σᵢ:x↦x^(q^i), i=0,1,2, of K in its algebraic closure. For a projective parameter on L, the three conjugates of an element are given by linear forms X₀,X₁,X₂ in two homogeneous coordinates, up to scalar. Each two forms are independent because the first three conjugates of the generator ratio are distinct. Write x₁=X₀/X₂. Then X₁/X₂=c x₁+d with c,d nonzero. Likewise the two coordinate ratios on W are y₁ and e y₁+f with e,f nonzero. These ratios never vanish or have poles on actual k-points of either line. Each first ratio determines its projective input uniquely, since it is a fractional linear coordinate.

Applying the first and third embeddings to each original projective equality gives x₁^a y₁^(±b)=κ with κ≠0. The other pair gives (c x₁+d)^a (e y₁+f)^(±b)=λ with λ≠0. These equations are necessary, so we can count over the algebraic closure.

Let g=gcd(a,b), r=a/g, s=b/g. The first equation gives g cosets x₁^r y₁^(±s)=κ′. Each admits a parametrization x₁=h t^s, y₁=j t^(∓r), with h,j nonzero. Indeed divide by any solution (h,j); since r,s are coprime the torus kernel has this parametrization, by Bézout's integer identity. Distinct parameter pairs are counted at most once in each coset.

For the product equation, clearing denominators in the second equality gives
$$
(c h t^s+d)^a(ej+f t^r)^b-\lambda t^{rb}=0.
$$
The constant term is nonzero and the degree is 2ab/g. Summing over g cosets proves 2ab.

For the quotient equation it gives
$$
(c h t^s+d)^a-\lambda(ej t^r+f)^b=0,
$$
a polynomial of degree at most ab/g. If it vanishes identically, the two binomials have the same distinct roots. Their root counts are respectively s,r, because p divides neither. This would force r=s and then a=b. If a≠b the ordinary degree bound summed over g cosets proves ab.

For a=b the original quotient condition is equivalent to [x/y]^a=[z]. For each such [r] the pairs arise by intersecting L′ with rW′. If two different scalar classes gave coincident whole lines, their ratio would stabilize W′. A scalar outside k stabilizing W′ makes W′ a vector space over the k-algebra it generates, which is a field. Its degree must divide two and hence equal two, forcing W′ to be a scalar multiple of that quadratic subfield. This contradicts the degree assumption on the ratio of its generators.

## Consequences for chart models of integer sets

Choose a common nonzero power step γ. On sets of exponents mapping to mutually distinct projective points in their respective lines, each weighted sum A n+B n′=c has at most 2ab ordered representations, with no restriction on c. The weighted difference A n−B n′=c has at most ab unless A/B is an integral or reciprocal power of the characteristic. Even in that exceptional case, an entire scalar/Frobenius line coincidence is necessary for more than gcd(a,|G|) solutions. With finite palettes of M and N allowed lines, sum the bound over MN pairs of lines.

Every row of 2b+2 consecutive exponent values of the form h+j(−b)^i (j≠0) with distinct projective images fails to lie on a single such line, even when b is a power of the field characteristic. Indeed its 2b+1 adjacent pairs have the same positive weighted sum e_(i+1)+b e_i=(b+1)h. For b≥4 any such finite row, translated to the nonnegative integers, is an ordinary B₃ set: at a first differing base exponent in an equal-sum relation the difference of multiplicities is nonzero of absolute value at most three and would be divisible by b. This produces a finite obstruction uniform across all chart characteristics for the reflected case, complementary to ProjectivePowerIncidences.md.

The finite checker enumerates every ordered-pair sum and difference fibre for complete cubic Singer lines in ten prime fields through 29. All target-line translates in those fields are handled by the resulting complete offset scan.

## Bounds from extension degrees

If the degree d of the generator ratio of L exceeds the p-free exponent a>1, at most **two** projectively distinct inputs [x] on L can have [x]^A on a prescribed target line. After removing Frobenius, divide out the a-th power of one generator and evaluate binary forms of degree a at (1,η). Evaluation is injective because d>a. For three projectively distinct inputs the a-th powers of their three binary linear forms are independent: take the first two as variables, then the third has a nonzero mixed coefficient of type U^(a−1)V since p does not divide a. Thus the three images cannot lie on a line. For b=6, four successive powers therefore already force extension degree at most six for every attempted chart, and stronger degree bounds hold in characteristics two and three.

There is an independent improvement for two lines of different field degrees. Write d,e for the degrees of the generator ratios and h=gcd(d,e). If d/h>a and e/h>b then **every** product or quotient fibre in the table has at most one ordered pair. Indeed ratios of two elements of a given line lie in its ratio subfield. For distinct projective points such a ratio is a nonconstant fractional linear transform of the generating ratio, so generates that same degree-d or degree-e subfield. For two colliding ordered pairs the a-th power of the first ratio belongs to the intersection of the two ratio fields, of degree h, because it equals a scalar times the ±b-th power of the second ratio. If the first sites are distinct this makes a generator of the degree-d field satisfy a polynomial of degree a over the intersection, contradicting d/h>a. The same argument forces equality of the second sites. This also applies after the independent Frobenius changes of coordinates.
