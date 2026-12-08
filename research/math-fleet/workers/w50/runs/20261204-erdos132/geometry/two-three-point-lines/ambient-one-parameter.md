# A one-parameter ambient field for every pair of intersecting three-point lines

Let $A$ be a planar set with at least seventeen sites, at most eight distinct distances, no four sites on a line, and no five on a circle. Suppose two distinct three-point lines meet at a point of $A$. In an oblique basis along these lines and up to similarity, the coordinates of all sites, and the field of all squared distances, have transcendence degree at most one over $\mathbb Q$. This statement bounds the dimension of possible boards; it is not a finite classification of the remaining one-parameter or algebraic boards.

Let the five pins be $0,u,au,v,bv$ with $u\cdot u=1$, $v\cdot v=t$, $u\cdot v=c$. The prior generic-shape theorem gives transcendence degree at most one for $F=\mathbb Q(a,b,t,c)$, and the matching theorem excludes the case where both triples are arithmetic progressions. If the pins use at least five colors, apply the field transfer with at most three uncalibrated distances. This proves the ambient statement for all those pin palettes.

For the remaining pin patterns, use the exact ten-edge order and orbit normalization of `patterns.py`. Every one of the 5,109 orbits with at most four colors has an exact real decision in `pin-feasibility.json`. Other palettes with more colors are not used in this part. The only five realizable low-color patterns with the two arms not both progressions are:

| Pattern | Pin colors | Normalized shape condition |
| --- | ---: | --- |
| 0120120331 | 4 | $t=1,\ b=a,\ c=1/2$ |
| 0120121333 | 4 | $t=1,\ b=a,\ 2-2c=a^2,\ a^4-a^3-a^2+2a-1=0$ |
| 0120122113 | 4 | $t=1,\ b=a,\ 2ac=1,\ a^3-2a^2-a+1=0$ |
| 0120211132 | 4 | $t=1,\ b=1-a,\ 2ac=1,\ a^3-2a+1=0$ |
| 0120121112 | 3 | $t=1,\ b=a,\ a^2+a-1=0,\ c=(1+a)/2$ |

These equations follow by substituting the partition into the ten squared pin lengths. In particular equality of the three internal lengths in the same order on the two arms gives $b=a$. Equality with the last two internal lengths interchanged gives $b=1-a$: the simultaneous equations $b^2=(a-1)^2$ and $(b-1)^2=a^2$ give this directly.

For an algebraic four-color pin shape, each exterior site has transcendence degree at most one over its pin field. With five pin spokes and four fresh labels, it either has an old spoke, putting it on a known circle, or repeats a fresh spoke, putting it on a known line. If any exterior site introduces a fifth color at the pins, adjoin that site, then apply the three-fresh transfer to its coordinate field. If none does, all projections are already recovered from the old palette.

For the three-color golden shape an exterior site with five distinct fresh spokes calibrates the full palette. If its doubled projections were algebraically independent over $\mathbb Q(a)$, every other site's three projection labels would have to satisfy all five spoke and norm polynomials identically. Specializing the two projections to $(3,7)$ in $\mathbb Q[a]/(a^2+a-1)$ leaves only two ordered triples among $8^3$. Two further samples give the same pair. There cannot be twelve exterior sites. Any other exterior site has an old spoke or a repeated spoke, hence degree at most one. If an exterior site introduces at least two fresh pin colors, add it and use the three-fresh transfer. Otherwise all exterior configurations have at most one fresh name in their pin words. The two-group displacement argument then puts every such site in the original pin field, irrespective of whether different sites use different fresh names.

Finally consider the four-color family with $t=1$, $b=a$, $c=1/2$ and $a$ transcendental. Suppose some exterior $P$ were not algebraic over $\mathbb Q(a)$.

* If it has an old spoke it cannot have two, or also satisfy a fresh-spoke equality. Two old circles, or a circle and a bisector, would determine algebraic coordinates. Thus its one known circle and four distinct fresh spokes calibrate all eight colors. There are twenty circle choices.
* With no old spoke it either calibrates four fresh colors with one repeated pin pair, or three fresh colors with two mirror pairs. In the first case there are ten pin-pair bisectors. In the second the unique possible axis of this generic homothetic shape interchanges $u$ with $v$ and $au$ with $av$.

For every calibrated circle or line, all possible spectator projections are determined by the eight named labels. Polynomial identities at the generic point of the circle or line must hold under rational specialization. Each old radius is realized by a known rational pin displacement; the checker rotates that displacement by rational isometries of $x^2+xy+y^2$ to sample each circle. It samples bisectors directly by an orthogonal displacement from the pair midpoint. Across all thirty choices, at most four index triples survive the three samples for any anchor. This excludes twelve exterior points.

On the remaining axis write $P=(s,s)$ in the oblique basis. Its three fresh squared lengths are $3s^2,\ 3s^2+1-3s,\ 3s^2+a^2-3as$. Together with the four old ones they leave only one free color. As before, a five-letter spoke word determines each position by two independent within-group differences. Of 32,768 words, nineteen occur at all three sample pairs $(a,s)$. At each of them only one word does not require the eighth color, and at most five other words can share any chosen value of that color. The actual upper bound is six exterior sites. Hence $P$ cannot be transcendental over $\mathbb Q(a)$.

The exact specializations are `golden-five-fresh.json` and `equilateral-four-colors.json`. The geometric algebraicity transfer uses `three-fresh-field-transfer.md`, and the larger pin palettes use `one-parameter-pin-shapes.md`. All specializations keep distinct index words even when specialized values coincide.
