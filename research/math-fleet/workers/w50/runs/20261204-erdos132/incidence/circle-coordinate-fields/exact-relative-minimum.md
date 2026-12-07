# Exact relative minimum for a fixed planar base and additional coordinate rank

Fix a finite planar base B of h≥2 distinct points. Work in complex coordinates. Let K be an algebraically closed, conjugation-stable subfield containing B, let D_B be the number of its positive distances, and let m(B) be the largest number of unordered pairs of distinct B sites exchanged by a single line reflection. This maximum is attained. Each reflection counted by the maximum is the perpendicular bisector of one of finitely many pairs, and 1≤m(B)≤floor(h/2).

For any finite A⊇B write d=trdeg_K K(A,conj A). The exact minimum among such extensions of coordinate rank d is

    d=2r:   D(A) ≥ D_B + r h + binom(r,2),
    d=2r+1: D(A) ≥ D_B + (r+1)h + binom(r+1,2) − m(B).

Both bounds are attained for every fixed B if K leaves the required number of algebraically independent real parameters; in particular this holds when K is the algebraic closure inside C of Q(B,conj B). The sharp witnesses have h+ceil(d/2) points. The lower bounds hold without prescribing the number of additional sites.

The absolute two-anchor positive-site argument already appears in W50's PositiveSiteBudget and ShapeDimensionBudget work. Here the base B is arbitrary, its full existing spectrum is retained, its actual reflection capacity sets the odd-rank correction, and the lower bounds also control nonquadratic algebraic extensions through the weighted form below.

## A reflected pair cannot be added after the reflection is known

Choose retained points z₁,…,z_s in chronological order, each outside the current field K_{j−1} that contains B and all earlier retained coordinates and conjugates. For any one line reflection σ consider the pairs exchanged by σ in U=B∪{z₁,…,z_{j−1}}.

If σ swaps two base sites x,y, its action is given by the field expression

    σ(t)=y−(y−x)(conj t−conj x)/(conj y−conj x).

Hence it cannot exchange a pair touching a retained site. The later endpoint, taking B-sites as earlier than every retained site, would be the image of an already known point under this K-defined expression. It would lie in its previous field. If there is no reflected B-pair, two distinct exchanged pairs would be disjoint. Their latest endpoints would then have different insertion times. The older pair defines σ before the later pair finishes, again a contradiction. Thus every reflection of U exchanges at most m(B) pairs, irrespective of s. This includes configurations with many sites on the reflection axis; fixed sites are not counted as pairs.

## New distances at one step

At step j let H=h+j−1. If the site extends the previous conjugation-stable field by two algebraically independent coordinates, all H ranges are new and distinct. A single old-valued range would make conj z rational in z, and a single repeated range would make conj z affine-linear in z. At a one-coordinate step outside the current algebraic closure, at most one range has squared value in the old field. An old value excludes every repetition, by the nonzero circle-plus-bisector quadratic. With no old value, repeated ranges pair sites across one common reflection through the observer. All collisions then account for at most m(B) disjoint pairs. A one-coordinate step therefore contributes at least H−m(B) new labels. Summing over a double and b single steps, with s=a+b and d=2a+b, gives the sharp weighted inequality

    D(A)−D_B ≥ s h + binom(s,2) − b m(B).

This proof remains valid with successive quadratic closures and with weights 2 for a fully fresh injective row, 1 otherwise, even for observers algebraic over the initial coordinates. A weight-one observer generates its conjugate over the current field. Weight is an upper bound on the number of needed field generators, while the displayed rank-specialized bounds use actual transcendence rank and an algebraic-closure tower.

At fixed d, replacing one double step by two singles raises the right side by h+s−2m(B)≥s. Therefore the lowest possible right side occurs for b=0 at even rank and b=1 at odd rank.

## Equality

Add r sites with independent real and imaginary coordinates over K. Every new pair involving such a site contributes a distinct new squared distance. For odd rank fix a reflection σ attaining m(B). Choose a real parameter transcendental over all current coordinates and put a final site with that parameter on the axis of σ. Its squared distance to each earlier site is a nonconstant quadratic polynomial in that parameter. Two of these polynomials coincide precisely for equal or σ-exchanged sites, as inspection of their constant and linear terms in axis coordinates shows. The independent generic sites introduce no new σ-exchanged pair. Thus the last step contributes exactly h+r−m(B) new positive lengths. This proves equality. The same choice with any number b of independent real parameters on that axis realizes the weighted inequality with equality after a generic sites: axis points are fixed and their ranges to different earlier sites introduce no extra collisions.

For canonical rarity, 2D(A)+2≤2R(A)+|A| converts any of these lower bounds into an absolute finite lower bound on R(A). When 2R(A)+|A|<2D_B+2h, the stronger pointwise statement in dense-core-reflection-obstruction.md also identifies the actual rich axis on which each nonquadratic observer must lie.

This is a conventional proof. Native status of its field/range, reflection-symmetry, finite persistence and summation components is recorded per declaration.
