# Rare distances after adjoining points to a regular polygon

Let the original points be the vertices of a regular m-gon of circumradius one, m ≥ 3. Adjoin t distinct points. Write R for the number of distance classes occurring at least once and at most m+t times. For every integer L with 1 ≤ L < m/2 the following lower bound holds:

    R ≥ floor(m/2) − t·(2 + 4L² + 2m/(L+1)) − binom(t,2).

In particular R ≥ m/2 − O(t m^(2/3) + t² + 1). This proves divergence for such sets when t = o(m^(1/3)). This is a restricted configuration theorem. The original question requires arbitrary planar configurations.

## Chords that can be lost

There are floor(m/2) original chord lengths. For each fixed chord each vertex has at most two neighbors at that distance. The unordered multiplicity is therefore at most m. An original chord remains rare if it is absent from the new pairs. Pairs between two added points account for at most binom(t,2) lengths. Consider one added point x. If x is the center it can touch at most one chord length. If x is on the original circle it cannot touch any original chord length: its angular separation from an original vertex would be a multiple of 2π/m, making x itself an original vertex.

## Two monotone cosine grids

Write s = |x| > 0 and assume s ≠ 1. Rotate coordinates so x points in the direction of angle zero. Reflect angles of vertices into [0,π]. The vertices fall into two angular lists (one from each semicircle), each an arithmetic progression of step δ=2π/m, with a possibly different initial phase. Endpoints can be assigned to either list. For a chord at angle φ=kδ, 1 ≤ k ≤ floor(m/2), and a vertex on one list at angle θ, equality of the two squared distances is equivalent to

    cos φ = a + b cos θ,    a = (1−s²)/2,    b = s.

Both angles are in [0,π], and b>0. Within each list, matches are ordered strictly increasingly in both indices. Suppose it has K matches. For consecutive matches record the positive integer gaps (i,j) in the list index and the chord index. The sums of all i and j together are at most m, by telescoping the two spans, each at most floor(m/2). At most m/(L+1) gaps have a coordinate larger than L.

## Why each small gap occurs at most twice

Fix i,j ≤ L and put α=iδ/2, β=jδ/2. The hypotheses imply 0<α,β<π/2. For starting angle θ let U and V be the mean and half-difference of cos θ and cos(θ+2α), respectively. Trigonometric addition gives

    U²/cos²α + V²/sin²α = 1.
    (a+bU)²/cos²β + b²V²/sin²β = 1.

Substitute the first equation into the second to eliminate V². The resulting quadratic in U has nonzero linear coefficient 2ab/cos²β. Hence it has at most two real roots. Different starts have different U because cosine is strictly decreasing on [0,π], including at the endpoints. Thus at most 2L² consecutive matches have both gap coordinates ≤L.

Combining the gap bounds gives K≤1+2L²+m/(L+1) per list (also true for an empty list). Adding the two list bounds and then the t single-point estimates proves the displayed inequality. Choosing L of order m^(1/3) gives the stated asymptotic. All constants are independent of the added points.

## Exact Lean objective and remaining obligations

The canonical root is OMA.S_erdos_132.main in statements/erdos-132.lean. It conjoins the two-rare-distance assertion for every set of at least five planar points and uniform divergence over all n-point sets. The configuration argument above does not remove the regular-polygon hypothesis. ChordSpectrum.lean develops the trigonometric and algebraic gap lemmas. The angular lists, counting bounds, and transfer to the canonical rareDistances definition still require Lean formalization.
