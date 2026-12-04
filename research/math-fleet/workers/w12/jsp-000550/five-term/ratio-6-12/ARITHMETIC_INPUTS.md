# Arithmetic for coefficients six and twelve at length five

The two packets use the same formulas, with independent divisor coordinates, reduction orders, quartic coefficients and numerical height receipts. They establish the arithmetic inputs for Gaudron's logarithm bound. The coefficient-six group is known with a full basis. The multiplier result below applies to coefficient twelve without requiring the completeness of a Mordell–Weil basis. A final classification requires the real-period and finite-reduction computations.

## Signed map, small vector, and pole trace

For r in {6,12} set F(X)=X(X²−1)(X²−4) and consider F(y)=rF(x), y>x≥3. The quotient is

    t=y/x,       z=5(t³−r)−8(t−r)/x²,
    D_r(t)=9t⁶+16r t⁵−50r t³+16r t+9r²,
    z²=D_r(t)=25(t³−r)²−16(t⁵−r)(t−r).

The two infinities O± have z/t³→±3. Since F(2x)/F(x)=8(4x²−1)/(x²−4)>32 and F is increasing for x≥3, 1<t<2. Write α=r^(1/5)>0, Pα=(α,5(α³−r)), Dα=Pα−O+. Dividing the original equation by x⁵ gives t⁵−r=5(t³−r)/x²−4(t−r)/x⁴. On (1,2), |t³−r| and |t−r| are at most r−1. Thus |t−α|<r/x² for x≥3, since the derivative of t⁵ is at least five and 4(r−1)/(5·9)<1 for these two r.

For x≥100 the interval up to α stays in [1,2] and |D′|≤1728+1896r. For r=6, α³<3 so D(α)>225, and for r=12, α³<5 so D(α)>1225. These bounds and the length <r/10000 give D>1 on the entire interval. The sign of z is negative since its distance to the negative signed pole ordinate is <68r/x². Consequently the Abel logarithm v for dt/z, t dt/z satisfies

    0<|v₁|<r/x²,     |v₂|<2r/x².

Every integer solution at 3≤x<100 is listed in heights.json in the respective folder. The small solutions are (3,4),(5,7) for six and (5,8) for twelve, all overlapping at length five.

For the signed difference class D_P=(t,z)−O+, the standard Kummer tuple is (0,1,t,16r t²+18t³+6z), by taking the polar formula at O−. Substituting the signed ordinate and scaling by x³ gives

    (0,x³,x²y,16r xy²+48y³−30r x³−48y+48r x).

Its projective height is bounded by 3log x+log(100r+400), since y<2x, x≥3 and the normalized last absolute value is at most 64r+384+30r+(96+48r)/9.

The polynomial t⁵−r is Eisenstein at 3 for both r, so ℚ(α) has degree five. The function z−5(t³−r) has simple zeros at the five chosen conjugates and at R_r=(r,5(r³−r)); its norm is −16(t⁵−r)(t−r) and it has triple poles at O±. Thus Tr(Dα)=3(O−−O+)−(R_r−O+). The following are independent finite witnesses that this trace does not belong to 5J(ℚ).

| r | p | #J(F_p) | s=1/(t−t_b), t_b | Reduced [#J(F_p)/5]Tr(Dα) |
|--:|--:|--:|--:|---|
| 6 | 163 | 31070 | 142 | (s²+61s+135,107s+161) |
| 12 | 103 | 10615 | 100 | (s²+43s+91,19s+92) |

Both reduced points have exact order five. Good reduction and Cantor arithmetic are verified directly in trace.gp. For six the Jacobian orders 255,301,471 at 11,13,17 exclude all rational torsion by prime-to-characteristic injectivity. For twelve the orders 143,483,592 at 7,17,19 do the same. A torsion difference Dα−Q for Q∈J(ℚ) would imply Tr(Dα)=5Q, impossible. Absolute simplicity follows separately from the S₆ branch action.

## Explicit height inputs

The basis convention is [(-1,z₁),(1,z₂),(−2,z₃),(2,z₄),(−1/2,z₅),O−], all based at O+. The ordinates are (21,15,6,42,141/8) at six and (39,33,12,60,285/8) at twelve. The six geometric points in each set are independent and generate a finite-index subgroup by the previous exact rank calculations. At coefficient six, the full-basis Magma run and the determinant-one change give index one.

For the integral sextic D_r the homogeneous polar numerator at a pair with elementary symmetric functions T,N is 18r²+16r T−50r T N+16r T N²+18N³. The exact quartic duplication tuple is recomputed by the interpolation proof in ../ratio32-arch/ARITHMETIC_INPUTS.md. The point coordinates and all rank-135 sample equations are recalculated on each curve, taking the rational points of numerator at most 100 and denominator at most 60 as starting inputs.

| Input | r=6 | r=12 |
|---|---:|---:|
| Distinct rational Kummer sample pairs | 379 | 340 |
| Largest quartic coefficient one-norm | 188515578817 | 8624662532353 |
| Upper bound hhat_(2Θ)−hκ over every number field | 9 | 10 |
| Upper bound hκ−hhat on J(ℚ) from HeightConstant | 10 | 13 |
| Upper coefficient-height bits for 32Dα | 10854 | 12237 |
| hhat(2Dα), strict upper bound | 30 | 34 |
| hhat(2G_j), common strict upper bound | 18 | 20 |
| Gram least eigenvalue, strict lower bound | 1/20 | 1/20 |

The polynomial four-tuple has integral coefficients and no geometric base points. Thus its largest archimedean coefficient one-norm contributes at most its logarithm divided by three to hhat−hκ, as proved in the coefficient-3/2 packet. For the algebraic pole, five exact doublings over the integral generator α clear rational denominators and remove rational integer content in the four polynomials in α. At finite places these integral entries contribute nonpositively to the upper height bound; at all archimedean places apply the power-basis coefficient bound with |α|<3/2 or 5/3 respectively. The resulting bound for hκ(32Dα), plus the table's universal upper discrepancy, bounds 256hhat(2Dα).

For Gram enclosures the 21 primitive Kummer height bit exponents at 128G_i and 128(G_i+G_j), i<j, enclose the undoubled canonical heights. Apply exact polarization, subtract the maximal uncertainty row sum and 1/20 times the identity from the midpoint, and check every leading principal minor is positive. The lower height discrepancies use the documented first HeightConstant return on the original integral models (reported 9.555807… at six and 12.367009… at twelve). The second returned values describe an archimedean term and are not needed. Thus for any D_P with sD_P=Σ n_j G_j,

    ||n||₂² ≤ 20s²(3log x+log(100r+400)+C_r),

where C₆=9 and C₁₂=10.

## Bounded multiplier at coefficient twelve

Write H for the group generated by the six stated controls of J(ℚ). Even without establishing its full index, every coset has a rational representative of canonical height <7/2. Indeed, apply the integral unimodular change of basis B whose columns appear in height_verify.py. Represent a rational coset in the real Mordell–Weil vector space, then subtract the nearest integer in each new coefficient coordinate. This gives coefficients in [−1/2,1/2]⁶. The positive-semidefinite quadratic height is convex. Its maximum on this cube is attained at a sign vertex. For each of the 64 vertices the exact interval Gram bound for (Bε)ᵀGram(Bε)/4 is <7/2. The chosen basis change has determinant one.

Consequently the naive projective Kummer height of each such representative is <7/2+13=33/2. It has a primitive integral projective tuple with all entries strictly below 15,000,000 in absolute value; the verifier bounds exp(33/2) by a rational Taylor sum and geometric tail. Geometric Kummer fibers contain at most two points. Bounding the number of integral tuples in the box without removing duplicates gives the unconditional index bound

    [J(ℚ):H] ≤ 2(30000001)⁴ < 10³¹.

For each D_P one can therefore choose a positive integer s<10³¹ making sD_P=Σ n_jG_j. With the two real period corrections m_j its signed linear relation has row (n₁,…,n₆,−s,m₁,m₂). Divide the entire row by the greatest common divisor d of its entries. The periodic logarithm relation divides by d as a real-vector identity. Since the target Mordell–Weil group is torsion-free, (s/d)D_P=Σ(n_j/d)G_j. The primitive row defines a split map J⁹→J by any integer Bézout section. Its image on the fixed endpoints is 2(s/d)(D_P−Dα), still nontorsion by the trace argument. The gap vector also scales by s/d. This is the correct replacement for the −1 coefficient of a full-basis computation. A separate proof of full index one permits taking s=1 immediately.

For both r, Gaudron's Theorem 3.1 uses n=9, g=18, t=2, y=1, D=5, H=0 and c₈=200^2600 in (14). The quotient metric, nonperiodicity under every proper-tangent subgroup and rational Kummer polarization L=2Θ are justified in ../ratio2/nonmatching/gaudron-review/REVIEW.md. For the Faltings height all six branch roots have |t_i|<30 at every embedding: when |t|≥30 the sum of the ratios of the four lower terms to 9t⁶ is at most 192/(9·30)+600/(9·30³)+192/(9·30⁵)+1296/(9·30⁶)<1. The monic scaled roots 9t_i are integral and their differences have modulus <540. The previous Thomae/Pazuki argument therefore gives 0≤hΘ≤(12/8)log540+log4<11 and |h_F|≤2(11+96log16·log13)<1500. The separate real-period enclosures supply the fixed polarized logarithm norms. All constants in the table and the multiplier bound concern these two coefficients of the five-term problem.

## Verification

Use python replay.py 6 --gp /absolute/path/to/gp or python replay.py 12 --gp /absolute/path/to/gp with PARI/GP 2.17.2 and the respective sibling arithmetic folder. Each stage compares exact bytes to the case-specific receipt. The default-unconditional Magma full-basis and height transcripts, and the six-column basis extract, are located in ../../root/next-ratios/. Their raw flags matter if full basis coverage is used.

[Gaudron (2006), §§3–4](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf) · [Müller's explicit Kummer coordinates and duplication](https://doi.org/10.1112/S1461157008000156) · [earlier finite rank certificate for six](../../c/ratio6/mask40/MASK40_EXCLUSION.md) · [earlier finite rank certificate for twelve](../../search2/ratio12/RANK_AND_LOCAL3.md).
