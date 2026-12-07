# Sharp two-radius bounds at a diameter pair

Take diameter sites a=(−1,0), b=(1,0), so D=2. Let E(d) count unordered edges of length d, and let I(d) count those incident to at least one pin.

| Sites | Squared radii | E(e), E(f) | I(e), I(f) | Edges surviving both deletions | Double-pinned sites |
| ---: | --- | --- | --- | ---: | ---: |
| 52 | 5/4, 17/16 | 53, 53 | 29, 29 | 48 | 8 |
| 51 | 256/125, 1088/625 | 52, 52 | 28, 28 | 48 | 7 |
| 48 | 49/20, 833/400 | 49, 49 | 25, 25 | 48 | 4 |

In the first row both lengths are frequent. Together the two colors lose exactly n+6 edges and retain exactly n−4. The middle row has one squared radius above D²/2, loses n+5 edges and retains n−3. In the last row both squared radii exceed D²/2. The loss is exactly n+2, and exactly n edges remain. Each row has 42 singly pinned sites, and every site other than the two pins appears in one of the two counts. Each configuration has a unique diameter pair. The three complete spectra have 563, 556, and 542 lengths, of which 561, 554, and 540 are rare. Thus the two displayed lengths are exactly the frequent lengths in each example. Their upper ranks are (42,76), (101,125), and (51,108), in the order in the table.

## Construction

Start with the pins. For each ordered pair of radii r,s taken from e,f, intersect the circle of radius r about a with the circle of radius s about b. For the first row take both intersections. For the middle row take both intersections except for (e,e), where only the upper intersection is retained. For the last row take just the upper intersection for every ordered pair. These choices produce ten, nine and six starting sites.

In each case take cos(η)=f/(2e), cos(ξ)=e/(2f), with both angles in the first quadrant. Put W=exp(iπ/6), U=exp(i(η−π/3)), V=exp(i(ξ−π/3)). For each radius r in {e,f}, add a+r Wˢ Uʲ Vᵏ for s=−1,1 and j,k=−1,0,1. For the final row multiply each of these 36 unit directions by the additional factor W. Finally add a+r(1−t²+2it)/(1+t²), for t=1/100 through 6/100. Take r=e for the first three values and r=f for the final three, except in the middle row where the split is four and two. The checker constructs these directions from algebraic coordinates.

## Exact arithmetic and reproduction

Run `node checks/two-pencil-sharp-counts.mjs` from the problem packet. The expected complete output is in `receipts/two-pencil-sharp-counts.json`. The program checks all 1,326, 1,275, and 1,128 unordered pairs, including distinctness, diameter and its uniqueness, and equality to each target squared length.

Each basis index represents a subset of pairwise relatively prime squarefree radicands. To multiply two basis elements, take the symmetric difference of their masks and multiply by all radicands in their intersection. All rational coefficients have a common positive denominator. The square classes of the radicands are independent, so this multiquadratic basis is linearly independent. To determine the sign of a+b√q, agreeing signs return their common sign. Opposite signs reduce to the sign of a times the sign of a²−qb² in the previous field. Comparisons terminate at a signed integer. All arithmetic that affects distances uses BigInt.

## The upper-half threshold

Suppose two distinct sites have identical ordered distances r,s to the diameter pins. Put Q=D², u=r², v=s², and let w be their squared separation. The planar Gram relation gives 4Qu−Qw−(Q+u−v)²=0. For u≤v this expression equals Q(Q−w)+2Q(2u−Q)+(v−u)(2Q−v+u). The first and third terms are nonnegative because every squared distance is at most Q. The middle term is strictly positive if 2u>Q. If h of the two chosen radii exceed D/√2, at most 8−h² sites can be doubly pinned, since h² ordered pairs of radii then admit at most one common site. This bounds the loss by n+6−h² and the number remaining below by n−4+h². The three rows give equality for h=0,1,2. The expression is unchanged when u and v are interchanged. More generally any ordered radius pair satisfying 2Q(u+v−Q)>(u−v)² also forces a unique site, because a second site would have w>Q. Thus only one site can have a specified pair of distances both exceeding D/√2. For the non-strict threshold, the other two vertices of a square have the same ordered radii from its opposite pins.
