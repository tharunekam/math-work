# Five rational horizontal projections for reflection stars of arbitrary length

For each fixed L≥5 there are field-essential L-level stars on n→∞ sites with

    limsup R/n ≤ L−1.

The construction includes five commensurable leaf projections and the centre projection. An arithmetic progression on the common horizontal grid contributes at most half as many distinct lengths to each of these six radial lists, up to an additive constant independent of the axis length. It complements the lower bound (L+3)/2 and the exact leading value for L≤6. The result involves no assumption that the remaining leaf projections are rational.

## Producing the quadratic with five prescribed rational squares

Write t_i=4^i for i=0,…,4. For a vector y of five numbers, interpolate a quadratic from its entries at t_0,t_1,t_2. Let D(y) be the pair of discrepancies at t_3,t_4. The linear operator D has as kernel precisely the value vectors of quadratics. Write ty for the coordinatewise product.

For an initial vector k, seek coordinates q_i=k_i+u+vt_i. Since (u+vt)^2 is quadratic in t, demanding D(q²)=0 consists of two linear equations

    2u D(k) + 2v D(tk) = −D(k²).

Their unique solution is a rational function of k wherever the determinant is nonzero. At an exact solution k_i²=Q(t_i), the determinant is nonzero whenever Q is a nonsquare polynomial and the five t_i are distinct in the working field of characteristic different from two. Indeed dependence would supply (u,v)≠(0,0) and a polynomial B of degree at most two with B(t_i)=(u+vt_i)k_i at the five sites. The two polynomials B(t)² and (u+vt)²Q(t) have degree at most four, hence agree identically. This makes Q a square in the rational function field, which is impossible for the quadratics with two simple roots, and for the linear polynomial, used below.

Fix L and use the real target Q_0(t)=(16^L+4)t−3−t², positive at all t_0,…,t_{L−1}. Its discriminant is positive, so it has two simple roots. With k_i=√Q_0(t_i) the two corrections vanish. By continuity, seeds close enough to these five real values give a nearby quadratic Q(t)=Ct−a−bt² with a,b,C all positive and Q(4^j)>0 at every j<L.

Impose a second approximation at p=1847 simultaneously. The verified six-level construction gives an integral base point

    (a₀,b₀,C₀) = (2967488,1847,3017296),
    (k₀,…,k₄) = (219,3012,6696,13512,25464).

These k_i square to C₀t_i−a₀−b₀t_i². Modulo p the polynomial is linear with nonzero slope 1145, so the determinant of the correction system is nonzero there. All interpolation denominators and the factor two are also invertible modulo p. The resulting square interpolation therefore preserves the base values modulo p² if the rational seeds have the same residues as the five integral base coordinates modulo p². Such rationals can approximate arbitrary real coordinates as closely as desired: take denominators N≡1 modulo p² growing without bound, and round the numerators to the desired residue class. The corrected q_i and the interpolated a,b,C then satisfy the real inequalities and the congruences at once.

The resulting a is a p-unit, b has valuation exactly one, and C is a p-unit. In the residue field a/C≡93 and 93^923≡−1 modulo p. Thus a/C is a nonsquare modulo p, whereas every 4^j is a square, so all Q(4^j) are p-units, at every j. The rational construction terminates for each finite L.

## The geometric configuration

Take P=(0,√a), Q_j=(√Q(4^j),4^j√b) for j<L, using the chosen signed rational q_0,…,q_4 for the first five horizontal coordinates. For any rational axis site, its squared distances to the centre and all leaves lie in the field K generated over ℚ by the square roots of all Q(4^j). All leaf–leaf squares and all axis–axis squares belong to K. The multiquadratic square-class descent proved in `essential-terminal-arbitrary-level-stars.md` gives √(ab)∉K because its rational radicand has odd p-valuation and every generator radicand is a p-unit. Every centre–leaf square is 4^j(C−2√(ab)). Hence there are exactly L marked lengths in one essential class.

Let B be m consecutive horizontal sites centred about zero with step 1/N, where N clears the denominators of all five rational projections. The axis has m−1 gaps. Each of the five rationally projected leaves, and P, supplies at most m/2+O_L(1) lengths to B. The L−5 remaining pins each supply ≤m lengths. Adding the O(L²) outsider pairs gives at most (L−1)m+O_L(1) distinct lengths. Every rare distance belongs to this spectrum.

The accompanying integer-and-fraction generator constructs a,b,C and the first five rational projections without floating-point root tests. It verifies the square identities, all L positivity and p-unit conditions, the p² coefficient congruences and the nonsquare residue. Independently reconstructed exact examples are included for L=5,7,12,20,64. All construction parameters are free of unproved arithmetic assumptions.
