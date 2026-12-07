# Excluding the weight-twelve-pivot equality case

In the regular ternary ambient model for MO-460505, fix a short of weight twelve. The sum of the squares of the remaining short weights is **at most 286**. This holds for every possible block system and every projective realization. The existence question for the model and the registered conjecture remain open.

The earlier [pivot packing bound](../../PIVOT-MARK-PAIRS.md) gives at most 288. Its [weight-class calculation](../../marked-weight-class-duals.json) leaves exactly one equality histogram: 32 nonpivot marks, each of weight three. The sum of the other weights is 96, so the sum of their squares is even. Consequently it suffices to exclude this histogram. The incidence assumptions below are precisely those of the equality reduction.

## Counting charts

Choose representatives in the seven-dimensional vector space over the field of three elements. Let z be the pivot. The 729 linear functionals f normalized by f(z)=1 parameterize the hyperplanes missing the pivot. Write n(f) for the number of the 32 marks in ker f. The short set is a cap. In particular, each nonpivot mark meets 243 charts, and each pair meets 81 because the marks and the pivot are independent. Project the 32 marks modulo the pivot and write ℓ for the number of collinear triples of projected projective directions. A projected independent triple meets 27 charts. A projected dependent triple meets none: the three original marks are independent and their span contains the pivot. With Mᵢ denoting the sum of binomial(n(f),i), this gives

| i | Mᵢ |
|---|---:|
| 0 | 729 |
| 1 | 7776 |
| 2 | 40176 |
| 3 | 133920 − 27ℓ |

Every chart has 364 projective points. Counting selected-plane incidences with its points gives 364+9n=4·109+9p, where p counts planes wholly contained in the chart. Thus n=8+p. In the equality case, each positive mark belongs to nine of the 72 nonpivot quadrangles, and any three vertices of a quadrangle span its host plane. The p contained quadrangles contribute four marks each, and all others at most two. Hence 9n≤4p+2(72−p), which gives **8≤n≤18**.

## The quadratic residue restriction

Over F₃ the incidence indicator of a mark m is 1−f(m)². After choosing coordinates in the six-dimensional affine chart space, n modulo three is therefore a quadratic polynomial. Let Rⱼ count the charts with n congruent to j. Diagonalize its quadratic part. A nonzero linear part on the radical gives the balanced triple (243,243,243). Otherwise complete the squares and translate. A diagonal part of rank r has all signs positive, or one sign negative: replacing coordinates (x,y) by (x+y,x−y) exchanges two equal signs. Rank zero is allowed. For each rank 0 through 6 start with counts (1,0,0). Adding a coordinate of sign s updates cⱼ to cⱼ+2cⱼ₋ₛ, with subscripts modulo three. Multiply by 3^(6−r) for the radical and rotate by the constant term. This generates **40 distinct ordered triples**, counting the balanced triple.

Three pointwise inequalities suffice to test all forty profiles. For each row, for every integer n between 8 and 18 inclusive,
    
    d binomial(n,3) ≥ a[n mod 3] + b n + c binomial(n,2).

| d | a₀ | a₁ | a₂ | b | c | Newly excluded profiles | Smallest excess above d·133920 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 810 | 806 | 796 | −194 | 33 | 36 | 162 |
| 15 | 3780 | 3757 | 3752 | −931 | 162 | 2 | 810 |
| 3 | 612 | 611 | 616 | −161 | 30 | 1 | 648 |

Here the excess is a₀R₀+a₁R₁+a₂R₂+bM₁+cM₂−d·133920. Its positivity contradicts the upper bound on M₃. For direct verification, the three pointwise slack rows, in increasing n order, are respectively (0,0,9,18,0,0,9,0,18,54,81), (0,27,63,54,0,0,0,0,99,243,432), and (0,9,9,0,0,0,0,18,45,81,144). The second row removes (243,0,486) and (162,162,405), and the third removes (0,0,729). Exactly **(R₀,R₁,R₂)=(0,243,486)** remains. The diagonal recurrence produces this pattern only at rank one, where the polynomial is 1+L² for a nonconstant affine linear form L.


## A shorter hand check of the residue profiles

The polynomial K(n)=(n−8)(n−13)(n−14) is at least 8 times the zero-residue indicator on 8 through 18. Its sum is 1296−162ℓ. This gives R₀≤162. Equality forces ℓ=0 and support only at sizes 8,12,13,14, with x₁₂=162. The first two moments then force x₈=351, x₁₃=0 and x₁₄=216. The resulting (162,0,567) has a zero residue frequency. A quadratic of rank at least three attains every residue: upon fixing the other three coordinates, the three-variable nondegenerate diagonal part has frequency multiset {6,9,12}. The ranks below three do not give (162,0,567) either. Thus R₀<162.

On the eleven allowed sizes the following pointwise bounds hold for the residue-two indicator:

    −(n−15)(n−13)(n−9)/35 ≤ [n≡2] ≤ (n−13)(n²−20n+94)/10.

Summing the left and right sides gives 1701/5+162ℓ/35 and 2997/5−81ℓ/5, respectively. Thus 341≤R₂≤599. Every rank of at least three gives R₀≥27·6=162 by the same three-variable slice argument. Rank two gives permutations of 81·(1,4,4) or 81·(5,2,2). Rank zero is constant. Among ranks zero, one and two, and the separately balanced radical case, the only pattern with R₀<162 and 341≤R₂≤599 is (0,243,486). This gives an independent human-scale proof of the profile reduction. [Exact rational Python replay](check-elementary-chart-inequalities.py)

## The minority layer

The charts of residue one constitute the affine hyperplane L=0. Write T for the sum of n on this layer. In chart coordinates each original mark defines an affine hyperplane. Two such hyperplanes have different normal directions because projection modulo z identifies no two mark directions. At most one mark hyperplane is parallel to L=0. Every transverse mark hyperplane contributes 81 incidences. A parallel one contributes either 0 or 243. Thus T belongs to {2511,2592,2754}.

For the seven remaining chart sizes 8,10,11,13,14,16,17, write Iⱼ for the indicator of residue j. Direct substitution gives

    3 binomial(n,3) + 6n I₁
      = 1040 I₁ + 952 I₂ − 224 n + 36 binomial(n,2) + 27 [n=11].

Summing and substituting the first two moments gives M₃=139968−2T+9x₁₁, where x₁₁ counts charts of size 11. Hence 2T=6048+9x₁₁+27ℓ and T≥3024. This contradicts T≤2754. The proof uses no group action on the marks.

As a second arithmetic check, [the executable census](check-unrestricted-equality.mjs) enumerates 2,366,804 integer chart histograms and also performs a rational simplex-vertex check. Its triangular recursion enumerates the integral moments, while its determinant calculations give the respective minimum third moments 134946, 134784 and 134460 for T=2511,2592 and 2754. Each exceeds 133920. [Machine-readable receipt](unrestricted-equality-receipt.json)
