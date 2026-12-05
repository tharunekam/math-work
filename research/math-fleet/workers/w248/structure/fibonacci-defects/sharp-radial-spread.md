# Sharp anti-concentration from the actual signed Fibonacci recurrence

Write g_j for the original signed sphere at radius j in SL₂(Z/n), extended by zero to all other integer indices. Let N=Σg_j, p_j=g_j/N, φ=(1+√5)/2 and q=1/φ. For any k distinct radii, with no assumption about their order or adjacency,

    Σ_selected g_j ≤ (N+26)(1−q^k).

Consequently every original peak has mass at most φ⁻²+O(1/N), and the probability that two independent uniform group elements have the same signed word length is ≤q³+O(1/N). More generally the limiting lower bounds on the Shannon and all positive-order Rényi entropies of the radial distribution are those of the geometric law (1−q)q^j on j≥0. The Shannon lower bound is (2+φ)log φ in nats. The variance of the true signed distance satisfies the stronger numerical estimate

    Var(D_n) ≥ φ³ − O((log n)²/N).

All constants are uniform over every principal modulus. The constants are optimal for the bilateral Fibonacci inequality alone. The group may have stronger bounds. These statements concern the true unsmoothed sphere coefficients and impose no hypothesis of unimodality.

## The positive defect measure and its moments

For all j put A_j=g_j+g_(j−1)−g_(j+1). The original signed geodesic Fibonacci inequality gives A_j≥0 at j≥4. The integral sphere begins 1,4,11,20,32. Define E at −1,0,1,2,3 by 1,3,6,5,1 respectively and zero elsewhere. The corrected measure C=A+E is nonnegative. For n>32, integral words in the radius-four ball have entries of absolute value at most 16 (a step at most doubles the maximum). Reduction is injective there and the five early negative defects cancel exactly. For 2≤n≤32 the attached exact census checks nonnegativity from the complete signed matrix spheres. At j<−1 there is nothing to correct.

As Laurent polynomials, C(z)=(1+z−z⁻¹)P_n(z)+E(z). Write S_r=Σ j^r g_j. Evaluating after zero, one and two logarithmic derivatives at z=1 gives

    Σ C_j=N+16,    Σ j C_j=S₁+2N+18,    Σ j² C_j=S₂+4S₁+36.

C is always supported on nonnegative radii, including when n=2. Its mean exceeds the true radial mean by 2+O((1+E D_n)/N). The finite coefficients identify a separate testable problem. Throughout all 1023 actual levels from 2 through 1024, C is also unimodal. Its first mode lies exactly 0,1,2,3 steps after the original first mode at respectively 3,673,346,1 levels. Only n=5 has offset three. This observed shape is unnecessary for any bound proved here.

## A backward estimate on the original balls

For m≥0 set t_m=q+(1−q)(−q)^m. Then t_0=1, t_1=1−q, and t_m=t_(m−1)+t_(m−2)−q for m≥2. All t_m lie between 1−q and 1. Telescoping the coefficients of g gives, with B_j=Σ_(i≤j)g_i,

    q B_(d−1)−g_d=Σ_(j<d) t_(d−1−j) A_j ≥ −16.

Indeed t_0 accounts for −g_d, t_0−t_1=q accounts for g_(d−1), and the recurrence gives coefficient q on every earlier g_i. The sum is finite after multiplying by the finitely supported A. Its lower bound follows from C≥0 and ΣE=16. Since 26q≥16, adding 26 auxiliary units below all physical radii gives B_(d−1)+26≥q(B_d+26) for d≥0.

Distribute the 26 extra units on negative integers as 26(1−q)q^j at radius −1−j, j≥0. The augmented cumulative mass F then satisfies F_(d−1)≥q F_d at **every** integer. For a finite set of k selected ranks its omitted mass is at least q^k times total mass: before the first selected rank the omitted mass is all the mass; at a selected rank the omitted amount does not change while cumulative mass increases by at most 1/q; at an unselected rank the entire increment is omitted. Passing beyond the last selected rank proves the assertion for any subset, including the k heaviest physical spheres. This is also an exact majorization of the augmented normalized law by the decreasing geometric law (1−q)q^j: their total masses are one and the geometric top-k sum is 1−q^k.

For α>1, convexity (majorization) bounds Σ p_j^α above by ((N+26)/N)^α (1−q)^α/(1−q^α). In particular the geometric squared mass is (1−q)/(1+q)=q³. For Shannon entropy write t=26/(N+26). The augmented law has entropy h(t)+(1−t)H(p)+t H(geom), since its two sources have disjoint supports. Majorization gives H(p)≥H(geom)−h(t)/(1−t), yielding the claimed lower limit. For 0<α<1, concavity gives (1−t)^α Σ p_j^α+t^α Σ geom_j^α≥Σ geom_j^α, proving the corresponding limit. The order-one and order-infinity endpoints also follow from the displayed entropy and mass bounds.

## A sharper variance bound from positivity at neighboring ranks

The convolution inverse of the Laurent multiplier 1+z−z⁻¹ on the unit circle has kernel K_j=k_j/√5, where k_j=q^(−j) for j<0 and k_j=(−q)^j for j≥0. Indeed K is absolutely summable and K_j+K_(j−1)−K_(j+1) equals 1 at zero and zero elsewhere. Thus g=K*(C−E). Since k_1=−q and all |k_i|≤1, positivity at j+1 implies

    0 ≤ √5 g_(j+1) ≤ −q C_j + (N+16−C_j) +16.

It follows that every atom of normalized C is ≤ q(N+32)/(N+16)=q+O(1/N). An integer random variable with maximal atom at most a for 1/2≤a≤1 has variance ≥a(1−a). For independent copies X,Y, twice the variance is E(X−Y)²≥1−Σ Pr(X=i)², and the sum of squares is at most a²+(1−a)². Hence Var(C normalized)≥q(1−q)−O(1/N) for large n.

The exact three moment identities imply Var(C normalized) = [N/(N+16)]Var(D_n)−4+O((1+E D_n)²/N). The genuine signed diameter is O(log n), with an explicit bound at b3fe88d02a7ef61253d6c352854ff1c63cdd62eb. Therefore Var(D_n)≥4+q(1−q)−O((log n)²/N). The constant is exactly φ³.

For sharpness within the recurrence class, take the bilateral probability p_(−j)=(1−q)q^j for j≥0 and zero on positive integers. It satisfies the exact nonnegative Fibonacci constraint, with equality on the growing side. Its corrected-free defect is supported at 0 and 1 with masses q and 1−q. Its variance is φ³, the top-k mass is 1−q^k and its entropies are exactly those stated above. This comparison establishes optimization over the limiting recurrence class, separately from the principal quotient problem.

The integer replay uses the genuine original sphere rows at 27769147d7fb329dddb1671e58eda862e7a092c1 and checks all corrected deficits, all three moments, and the complete finite-range shape claim.
