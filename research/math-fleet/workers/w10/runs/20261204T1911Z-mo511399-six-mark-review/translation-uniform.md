# Four fixed gaps suffice for a finite six-mark search

In the constant-y-coefficient cubic chart, fix just the four successive gaps of the five smallest positive integer marks. The sixth mark, the common translation of all marks, and all three distinct positive integer slopes can be unbounded at the start. Each of them nevertheless has an effective bound. This assertion uses the chart hypothesis throughout.

## Bound on the sixth mark relative to the first five

Let μ=(x1+...+x5)/5, W=x5−x1, T=x6−μ. Then T<1024(W+1). Suppose on the contrary that T≥1024(W+1). Set δ=W/T≤1/1024. In the coordinate Z=(X−μ)/T the first five marks ξ_i have sum zero and absolute value at most δ, while the sixth is 1. Transform R to the monic cubic T⁻³ R(μ+TZ) and G to the monic sextic T⁻⁶ G(μ+TZ). Their residual cubic is a positive multiple of ∏(Z+w_j), where w_j=(μ+1/a_j)/T>0. The difference of any two w_j is at most 1/T.

Write E_j for the j-th elementary function of the five ξ_i. Then E_1=0, E_2=−Σξ_i²/2, |E_2|≤5δ²/2, |E_3|≤10δ³, |E_4|≤5δ⁴, |E_5|≤δ⁵. In this coordinate let v be the unknown constant of the monic cubic and let h be its linear coefficient. Its quadratic coefficient is −1/2 and h=−1/8+E_2/2. Set q=1/8+E_3+E_2/2, r=h²−E_4−E_3, and s=E_5+E_4. The residual cubic has ascending coefficients

g0=v²−E_5,  g1=2hv+s,  g2=−v+r,  g3=2v+q.

At δ=0 the corresponding expressions (at the same v) are f0=v², f1=−v/4, f2=−v+1/64, and f3=2v+1/8. Write I2(g)=g2²−3g3g1 and I1(g)=g1²−3g2g0.

First control the perturbations. The bounds above give |q−1/8|<1.3δ², |r−1/64|<δ²/3, |h+1/8|≤5δ²/4, and |s|<6δ⁴. The positivity g2,g3>0 then bounds −1/15<v<1/60. For either g or f we have |g0|<1/200, |g1|<1/56, |g2|<1/11, |g3|<1/6, and the same four inequalities for f. The differences in ascending coefficient order are bounded by δ⁵, δ²/5, δ²/3, and 1.3δ². Expanding the two quadratics gives

|I2(g)−I2(f)| < [2/(11·3)+3(1.3/56+1/(6·5))]δ² < δ²/4,

|I1(g)−I1(f)| < [2/(56·5)+3(1/(3·200)+δ³/11)]δ² < δ²/80.

Second use the three closely spaced roots of g. For any triple the identity (Σw)²−3Σ_{i<j}wi wj=Σ_{i<j}(wi−wj)²/2 yields I2(g)≤3g3²/(2T²)<1/(24T²). Apply the same identity to the three pair products wi wj. Their differences have magnitude at most max(w_i)/T, and g3 max(w_i)≤g2. This gives I1(g)≤3g2²/(2T²)<1/(80T²). Both invariants are nonnegative.

Put z=64v. Direct expansion gives 8192 I2(f)=5z²+8z+2 and 262144 I1(f)=z²(3z+1). Since (δ²+T⁻²)≤1024⁻², the previous estimates imply

|5z²+8z+2|≤1/512,    |z²(3z+1)|≤1/320.

On [−3/10,3/10] the first polynomial is increasing and has minimum 1/20. Thus |z|>3/10. The second bound gives |z+1/3|<0.012. The derivative of the first polynomial has absolute value below 5 in this neighborhood, whereas its value at −1/3 is −1/9. Hence its absolute value exceeds 1/9−5·0.012>1/20, a contradiction.

## Bound on the translation and slopes

Set y_i=x_i−x1, so y1=0. The four fixed gaps specify y2,...,y5; the preceding bound gives only finitely many y6 because x6−μ=y6−(y1+...+y5)/5. For this fixed sextuple of offsets form l1,l2,l3 from the ordinary cubic coefficient plane in README.md. Writing h=x1 and w_j=h+1/a_j, one must have

l1 Σ_{i<j}wi wj+l2 Σ_i wi+l3=0.

If l1≠0, this forces 3|l1|h²≤3|l2|(h+1)+|l3|. If l1=0 and l2≠0, it forces 3|l2|h≤|l3|. A single nonzero l3 is impossible. If all three vanish then the quadratic coefficient of the residual cubic equals its leading coefficient times the negative number −Σ y_i/2, whereas the actual positive branch-root magnitudes give a positive quadratic coefficient. Thus h is effectively bounded in all viable cases. The complete finite scalar-slope procedure in README.md applies to each resulting absolute sextuple.

The bound arises from the absence of a triple-root residual cubic for the limiting sextic Z⁵(Z−1). Its coefficients and constants above make that exclusion uniform, including when the original slopes or translation tend to infinity.
