# Span seven with both common high offset and arbitrary scalar thinning

The cubic span-seven lower bound holds under the combined freedoms of the preceding two obstruction notes. Let the available high labels be [d,d+1] with any d≥0. At each high label allow an interval of scalar representatives of width w∈[0,1] with arbitrary center; zero widths can represent entirely omitted high sites. Under the uniform scalar-interval separation criterion of ThinnedScalarRadixObstruction.md, put p=∫w and let β be the scalar radix. Then
```
β(1+d) ≥ 7 p³.
```
Thus the full projective/scalar peak 7^(−1/3) cannot be improved in this model by combining translations, nonconstant scalar centers, permanently missing high intervals, and location-dependent truncations of the scalar bands. The statement is an optimization of the interval certificate only.

As in the preceding note rescale w and β by ess sup w, so sup w=1, β≥3, and write δ=1−p, L=1+d. We may use the padded Schur/chain inequalities from that note at occupied positions. In averaging, if the probability that one required position is absent is at most C a (a=measure of missing highs), and the expected total width deficit of all occupied positions in the comparison is at most C' (δ−a), then an all-present comparison has deficit at most C' δ whenever Cδ<1. This uses (δ−a)/(1−Ca)≤δ and avoids treating missing sites as available scalar bands.

## The three sampling bounds

1. For d<1 a translated Schur triple gives
```
β ≥ 5−3δ/(1−d)             when δ<(1−d)/3.
```
In the three-uniform order-statistic construction of ThinnedScalarRadixObstruction.md, let x=d+(1−d)U₁, y=d+(1−d)(U₃−U₁), z=x+y. The first two marginals are those of the first two ranks scaled into [d,1], while the third is the top rank shifted right by d after the same scaling. Its unshifted density is increasing. Consequently the sum of densities is ≤3/(1−d) over the entire high interval, including the right-hand tail where only the shifted term remains. The padded Schur inequality adds two unit-width anchors.

2. For d<1/2 a translated five-site chain gives
```
β ≥ 7−6δ/(1−2d)            when δ<(1−2d)/6.
```
Take the three increments x,y,z of the six-rank construction, multiply each by λ=1−2d and add d to each. The two partial sums move to x+y and x+y+z. In the relative coordinate t=(physical−d)/λ, the first three marginals use the first, third and second rank densities without translation; the fourth rank moves right by e=d/λ and the sixth rank moves right by 2e. Write f_j for the j-th order statistic density and extend by zero outside [0,1]. On [0,1] both f₆ and f₄+f₆ are nondecreasing: f₆=6t⁵ and (f₄+f₆)'=30t²(6−16t+11t²)≥0. It follows that f₄(t−e)+f₆(t−2e)≤f₄(t)+f₆(t) on [0,1]. For 1<t≤1+e, only these shifted terms remain and their sum is at most 6 using the same monotonicity up to 1. For t>1+e only f₆ can remain and is ≤6. Hence the five marginals have total density ≤6/λ in the original high coordinate. Apply the chain inequality with two unit-width anchors.

3. For d<2 a direct three-versus-two comparison gives
```
β ≥ 5−13δ/(2−d)            when δ<(2−d)/5.
```
Choose H uniformly on the interval [3d,2(d+1)]. Put x=H/3 and y=H/2, so 3x=2y. Their density bounds are 3/(2−d) and 2/(2−d). Thus missing-site probability is ≤5a/(2−d), and the expected deficit of 3w(x)+2w(y) restricted to present sites is at most 13(δ−a)/(2−d). The scalar condition gives β≥3w(x)+2w(y). This uses repeated high labels only in the interval-certification sense specified in the preceding notes.

## Covering all d and δ

For d≥4/3, βL≥3L≥7. For 2/5≤d≤4/3, the case 7(1−δ)³≤3L is automatic. Otherwise
```
δ < δ₀ = 1−(3L/7)^(1/3) ≤ 2(2−d)/13 < (2−d)/5.
```
The middle inequality follows at both endpoints d=2/5 and 4/3 and throughout by convexity of 1−(3(1+d)/7)^(1/3). Bound 3 applies. At δ=0 its left side after multiplication by L is 5L≥7, and at δ=δ₀ it is at least 3L=7(1−δ₀)³. The difference between its linear left side and 7(1−δ)³ is concave in δ, proving this range.

Now let 0≤d≤2/5 and set δ₁=(1−2d)/6, δ₂=(1−d)/3. For δ≥δ₂, the base bound 3L suffices because 3(1+d)≥7((2+d)/3)³ on this d interval (concavity, check endpoints). On [0,δ₁) use bound 2. Its comparison with 7(1−δ)³ is again concave in δ. At 0 it holds immediately and at δ₁ it reduces to 6(1+d)≥7((5+2d)/6)³, also true by checking the endpoints in d via concavity. On [δ₁,δ₂) use bound 1. At δ₂ it gives 4L, which more than suffices. At δ₁ the comparison after multiplying by the positive factor 216(1−d) is
```
97−67d−234d²+364d³+56d⁴ ≥0.
```
The first three terms alone are positive for 0≤d≤2/5. Concavity in δ finishes the proof. All strict sampling thresholds at transitions are covered by the adjacent bound. Full bands, d=0, and the original constant tag achieve equality.