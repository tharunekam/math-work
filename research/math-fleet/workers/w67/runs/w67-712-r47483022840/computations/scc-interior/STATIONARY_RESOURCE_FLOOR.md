# A quantitative excess-resource floor throughout the mass-three square

In a finite positive support-minimal stationary coefficient-eight counterexample suppose both part masses satisfy A,B≤3. Write α=B−1 and W_A=Σ_{i∈A}p_i e_i(B−U_i). Then

    W_A > 33α/(19400+1200α) > 1/2400.

Interchanging the parts gives the other bound. This applies for arbitrary numbers of atoms, with the original first moment Z<1/2. We use the stationary side-cost and full-pair inequalities in FOURTH_MOMENT.md and the deletion theorem EXCESSIVE_SOURCE_TRIM.md.

## Uniform margin in the excess-free row inequality

Use the original moments Z_A,Z_B,D_A,D_B, k=Z_A/Z, x=D_A/Z and y=D_B/Z. These satisfy the one-sided chart constraints 1/3≤k≤2/3, 0≤x≤2k−2/3 and 0≤y≤4/3−2k, regardless of where the excess is supported. Let a denote any real parameter in [1,3]. Define

    c=1−[1+(a−2)k−y]/a,    L=1−cZ,
    F=4L²+2Z²k²−2Z−(2a−3)Zx+3Zy−[9a(a−1)/(8L)] Z(x−x²/k).

Then F>33/100. For the monotonicity, c=[(a−1)(1−k)+k+y]/a≥1/3 and c≤1 from the original chart constraints. Thus L≥1/2. Differentiate F in Z with a,k,x,y fixed. The last derivative is nonpositive since d(Z/L)/dZ=1/L², and

    F′≤−8cL+2k²−2+x+3y
       ≤−4/3+2k²−2+(2k−2/3)+(4−6k)
       =2k²−4k<0.

It suffices to use Z=1/2. Put K=1+b, A₀=1+2a₀, Y=2(1−b)d and H=3A₀+3+(A₀−2)K−Y on the original unit chart (here A₀ is the arbitrary parameter a). The polynomial P₀ in ONE_SIDE_EXCESS_THREE.md satisfies F(1/2)=P₀/[72 A₀² K H]. The denominator has power form

    72(1+2a₀)²(1+b)[5+8a₀−b+2a₀b−2d+2bd].

The replay computes its elevated Bernstein coefficients at tensor degree (5,4,2,3) and reuses the pinned verified coefficients of P₀. For a power t^p the elevated coefficient at i is binom(i,p)/binom(n,p). Testing positivity of 100P₀−33·72A₀²KH by exact midpoint de Casteljau splits takes 18 nodes and 10 positive leaves. This proves the real parameter margin on the entire closed box.

## Transfer after trimming the excessive part

Assume W_A is at most the claimed bound and put W=W_A. From (A−1)(B−1)>1/2 and A≤3 we have α>1/4. Remove all A vertices with e_i≥α/2, and write a=A′, s=A−a and ε for the lost B outgoing mass. The trim estimates give ε≤2W/α, T′_A≤2W/α, E′_A≤2W and |s−T_A/α|≤2W/α². By the original edge identity A−T_A/α=(B−Z+T_B)/α≥1+1/(2α). Since the assumed W has 4W≤α, this implies 1≤a≤3. Also Z′_B≤1. The A residual moments and all surviving A outgoing degrees are unchanged.

Write S′_B=Σ_B q_b U′_b(a−U′_b) and W′_B=Σ_B q_b e′_b(a−U′_b). The exact row identity gives

    S′_B/a ≥ L+W′_B/a−(1+1/a)ε.

Indeed Z′−Z≤ε and the total change of Z_B−D_B is at most ε in absolute value, since r−r² is 1-Lipschitz on [0,1]. The surviving nonnegative T′_A is allowed to drop out. Also W′_B/a≤B(a−1)²/(4a)≤1 by e(a−1−e)≤(a−1)²/4 and a,B≤3. Because L≤1, the last display implies

    4(S′_B/a)² ≥ 4L²+(8L/a)W′_B−32ε.

This uses the square tangent at L+W′_B/a and discards its nonnegative final square term. The row fourth moment also gives 4(S′_B/a)²+2(T′_A−Z_A)²≤8Q′+2a(D_A+E′_A).

The induced cover and marginal-error bounds give 8Q′≤8M′+6(J′_A+J′_B)+24 e′_max ε, where e′_max≤2. Also 8M′≤2Z−3(D_A+D_B)+3sε since P′≤2Z+3sε and D′≥D. The excess-weighted incoming charge on the trimmed A part is J′_A≤Z′_B T′_A≤T′_A. Combining these estimates with 2(T′_A−Z_A)²≥2Z_A²−4Z_A T′_A yields the original one-sided row inequality at parameter a with additive error at most

    (3s+48+32)ε + (6+4Z_A)T′_A +2aE′_A
      ≤ 89ε+8T′_A+12W ≤ (194/α+12)W.

Specifically the remaining charge is 6J′_B−(8L/a)W′_B. OVERFLOW_RESOURCE.md gives (J′_B)²≤(a−1)(D_A−D_A²/Z_A)W′_B without stationarity of the induced graph. Young's inequality absorbs that charge into [9a(a−1)/(8L)](D_A−D_A²/Z_A), exactly the last term in F. Therefore F≤(194/α+12)W≤33/100, contradicting the uniform margin. The resulting lower bound increases with α, and at α=1/4 it equals 33/78800>1/2400.

Run `node verify_stationary_resource_floor.mjs` in the existing SCC directory. The replay verifies the source Git blobs of the earlier two Bernstein charts, checker and receipt, reruns that checker, proves the stronger ratio by exact subdivisions, and tests the row formula on 12,600 rational parameter choices.
