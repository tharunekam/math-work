# Multiplicative orbits and pairs of triads

Given a 3×3 additive cube grid X, scale it so X₀₀=1, and define Mᵢⱼ=Xᵢⱼ/(Xᵢ₀X₀ⱼ). It consists of positive rational cubes. Its first row and column are 1, and it has rank exactly two. In fact Mᵢⱼ=1−(1−1/Xᵢ₀)(1−1/X₀ⱼ). Thus write Mᵢⱼ=1+pᵢqⱼ with p₀=q₀=0 and p₁p₂q₁q₂ nonzero. Neither p₁=p₂ nor q₁=q₂ occurs for a distinct grid.

Conversely, at fixed M, the complete family of normalized additive grids in its orbit under row/column scaling by nonzero rational cubes is

    Aᵢ=1/(1+s pᵢ), Bⱼ=1/(1−qⱼ/s),
    Xᵢⱼ=Aᵢ+Bⱼ−1=MᵢⱼAᵢBⱼ.

Here s is finite and nonzero. The four nontrivial denominators must be rational cubes, and positive lifts require all four to be positive. Check pairwise distinctness after lifting. The rank-one factorization of M−1 is unique up to a reciprocal scalar, proving that all lifts occur. The four cubic radicals define a degree-81 geometric cover of the s-line. Independence follows from the four separate simple zeros, at −1/pᵢ and qⱼ. Distinctness of these zeros is equivalent to the nonzero entries and distinct axis factors already specified. With the two further branch points 0 and infinity, all six inertia groups have order three. The genus of its smooth projective model is 82. This is a fixed-orbit finiteness statement, by Faltings, and gives no uniform bound over all M.

## Building the base from a determinant

Write the lower 2×2 block of M as (x³,y³;z³,w³). Its six determinant monomials have roots in the two triples

    (xw, y, z),    (yz, x, w).

The products of these triples agree identically. Their sums of cubes agree exactly when det M=0. Conversely, let (a,b,c), (d,e,f) be two positive rational triples with equal products and equal sums of cubes. Put k=a/(ef)=d/(bc) and

    x=ke, y=kb, z=kc, w=kf.

The determinant triples are precisely k(a,b,c) and k(d,e,f), so this recovers the entire base up to degeneracies with zero minors. All nine ratios between an even monomial root and an odd monomial root are the cross-ratios of the rectangle roots, each up to orientation. Indeed each two opposite-sign permutations share precisely one cell, which cancels. The four-rank theorem in fixed_ratio.md therefore applies to every one of these nine ratios and their inverses. Known two-triad parameterizations are cited in Table 1 of [Youmbai–Zargar–Voznyy](https://arxiv.org/pdf/2408.13867).

For a rational moving pair example, take parameters r,s and the diagonal cubic

    (1−r³)u³+(1−s³)v³+1−(rs)⁻³=0.

A point yields triples (u,v,1) and (ru,sv,1/(rs)). Two cyclic permutations give rational points P=(1/(rs),1/s), Q=(1/r,1/(rs)). At (r,s)=(2,3/2), the tangent at P gives T=(−5/4,11/6); the line through T and Q meets the curve a third time at (3/118,131/177). Clearing common denominators gives the positive triples (9,262,354) and (18,393,118), genuinely different in all six entries. This base point has nonzero minors and hence a real positive lift for some s (since here x,y,z,w<1, p₁,p₂<0 with q₁,q₂>0 and there is an interval qⱼ<s<−1/pᵢ).

Nevertheless its entire orbit is arithmetically impossible over Q. Take q₁=1, so that x,y,z,w are 9/118,3/59,9/131,3/131 and the residues of p₁,p₂,q₂ modulo 97 are 76,68,91. If the valuation of s is positive then the quotient of the last two denominators reduces to q₂ or its inverse, a noncube in F₉₇. If the valuation is negative then p₁/p₂ would reduce to a cube. If s is a unit, none of the 96 residues makes all four denominators residue cubes, even allowing zero. verify_global.py checks the finite residue statements exactly. All sufficiently close 97-adic specializations of the displayed moving pair have the same obstruction. There is also a uniform rational obstruction when either r or s is fixed at an excluded cross-ratio, irrespective of the other parameter or choice of point on the diagonal cubic. In particular no specialization on the complete r=2 slice can lift to a positive distinct grid, since it already demands a rectangle with cross-ratio 2.

This determinant construction provides abundant arithmetic base points. A pair of equal-product, equal-cube-sum triads alone does not give a positive additive cube grid. The practical constraint is finding an orbit that has a simultaneous four-radical lift.
