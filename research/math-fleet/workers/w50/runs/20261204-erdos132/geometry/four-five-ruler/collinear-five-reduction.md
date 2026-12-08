# Five internal distances on four collinear sites

Take four distinct sites on a line with coordinates in increasing order and positive consecutive gaps `a,b,c`. Reverse the order so `a≤c`. If `a=c`, there are at most four distinct distances. For `a<c`, the total is strictly larger than all five proper lengths `a,b,c,a+b,b+c`. The only ways two of these five proper lengths can agree are `a=b`, `b=c` and `c=a+b`. Thus exactly five lengths imply a three-term progression among the pins. In the last case the progression uses the first, third and fourth pins. A reflection puts the fourth pin at a positive coordinate relative to the center of the three-term progression. Rescale all coordinates to write the pins as `−d,0,d,t` with `d=1−t` and `0<t<1`. The five old squared distances are `d²,4d²,1,t²,(1−2t)²`. The collision and non-five-distance steps in the open interval are `1/3,1/2,2/3,3/4`.

With an eight-distance spectrum, three additional values are available. No line contains five sites in this reduction. A set of at least seventeen sites therefore has at least thirteen sites off the pin line. Since an unsigned position `(x,y²)` can support two sites, at least seven unsigned positions are needed. For four pins with five old distances a point off the pin line has at least three distinct spokes. Indeed, two would partition the four pins into two pairs with equal midpoint, making the pins symmetric; symmetry gives at most four internal distances.

Write `A,B,C,D` for the squared distances to the four pins in the stated order, and `U=x²+y²`. They obey
```
A-2B+C = 2d²
d(D-B-t²) + t(A-B-d²) = 0
2dx = A-B-d²
4d²y² = 4d²B-(A-B-d²)².
```
They follow by expanding `(x-p)²+y²`. Conversely, `A,B` fix the abscissa and squared height, the first equation fixes `C` and the second fixes `D` since `d>0`.

## A site with three new spoke distances

If its four spokes are distinct, one must be an old length. Specifying which pin has which of the five old values gives twenty charts. With `v=2x` the condition fixes `U=old-p²+pv`; the four spokes and the whole palette are affine in `v`. Otherwise its three distinct spokes must all be new, and a repeated pair of pin spokes fixes `2x=p+q`. There are six choices of pair, each yielding a chart affine in the remaining coordinate `U`. Every actual palette occurs in at least one of these 26 charts.

For each ordered assignment of eight labels to the four spokes, substitute the two required interpolation equations. Each has the form `g₀(t)+g₁(t)v=0`. Their determinant either vanishes identically or forces the step into its finite real root list. Also isolate roots of all coefficients. At generic rank one the compatible word fixes `v` as a rational function; at rank zero it is unrestricted. Two different rational functions can agree only at the roots of their cross-multiplied difference, also added to the projection. A generic section with a zero or repeated label remains inadmissible unless its rank or formula degenerates, already handled by the coefficient list.

There is exactly one unrestricted word in every chart. The largest number of words on any single generic section, including the unrestricted one, is **three**. This is strictly below the seven unsigned positions required. The chart projections isolate 15,621 chart–step incidences in the open interval. For a specified algebraic step the [real population checker](high-physical.js) computes the exact affine rank again, merges sections by exact algebraic equality, tests positive labels and height, restores the two signs, and checks 13-cliques in an interval superset of the physical distance graph.

## All sites with at most two new spokes

Any unsigned off-line site has either at least two spokes with old values, or one old spoke and a repeated pair. The two-old option recovers its abscissa from subtraction of distances to two different pins. In the other case the abscissa is the midpoint of the equal-spoke pins. The known squared distance fixes its squared height in both cases. Removing identical rational formulas and identically zero heights gives 182 candidates. The old and fresh values of these candidates use 280 rational forms. With a budget of three new values per configuration only 290 generic unions of candidate fresh-label subsets are possible. Their largest unsigned population is three. Every further coincidence of distinct spoke-value functions is a root of one of 11,478 integer polynomials from [low-projection.js](low-projection.js). The real checker restores both signs when the height is positive, keeps every eligible palette, and permits an edge whenever its squared-distance interval meets the current palette or can still be added within the budget. The population requirement is thirteen off-line sites.

[FiveDistanceRuler.lean](FiveDistanceRuler.lean) records the interpolation equalities and the seven-unsigned bound. Both exact programs count ordinary, distinct site positions.

## Completed real census

There is no set of order seventeen or larger obeying these hypotheses. The low-spoke projector isolated 6,909 distinct steps. At every one, the relaxed test of the three extra labels already left fewer than seven unsigned points in every palette, before any pair test. The 15,621 high-spoke chart–step incidences gave 180,146 positive fixed palette sections. No exceptional step allowed more than three unrestricted words. Only six fixed sections admitted seven words; after both signs were restored, every candidate pool failed to contain a 13-clique in the allowed pair-distance graph. The largest pool tested had fourteen signed candidate sites.

The full [bound receipt](verified.json) can be replayed with `node complete.js`. Running `node complete.js --recompute` regenerates the algebraic supports and every physical grade from the stated pins. This is an ordinary exact exhaustive result. The scalar interpolation source in [FiveDistanceRuler.lean](FiveDistanceRuler.lean) covers the algebraic recovery identities separately.
