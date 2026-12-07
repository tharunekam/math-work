# Two upper-ranked lengths at an arbitrary centre set

Let A be an n-point Euclidean planar set and W⊆A a c-point set. Choose q≥1 distinct lengths among the largest K realized distances. If m(y) counts their distinct neighbours of y in W, then

    Σ_{y∈A} max(0,m(y)−1) ≤ (64q²K²+16qK)c.

For two globally frequent lengths this implies a quantitative lower bound on the number of globally frequent distances pinned at every site exposed after deleting a small fixed fraction of A. The proof below first derives a two-radius estimate with an adjustable cutoff J≥2,

    I ≤ n +(32J+16K)c + 64K³ n/J,

where I counts ordered d/e incidences. Localizing its heavy-site count to W∪H then proves the stated uniform estimate, including palettes with more than two lengths. The independent elementary bound I≤n+4c(c−1) is better for small centre sets; both bounds apply simultaneously.

## Simple boundary intersections of disks

Take finitely many closed disks around distinct centres with positive radii. For each point on the boundaries of exactly two disks and in the interiors of all others, charge it to the disk i with larger radius (break a tie by any fixed order). At most two points are charged to each disk. To see this, centre its radius-r circle at the origin. For every other disk with centre q≠0 and radius s≤r, its restriction to the circle is

    ⟨q,x⟩ ≥ (r²+|q|²−s²)/2 > 0.

The feasible directions for this inequality form a closed arc shorter than a semicircle (or the empty set). Intersecting all these arcs gives a connected closed arc or a singleton whenever a charged witness exists. For example, cut angular coordinates at the antipode of any common feasible direction. All the arcs then become ordinary closed intervals containing that direction. A point satisfying one of the inequalities at equality must be an endpoint of the resulting intersection. Thus there are at most two charged points per disk. Tangencies pose no extra case beyond a singleton interval. Independently, the same O(c) result follows from planar power-diagram adjacency, as observed by the W50 owner. The two-per-disk argument applies to arbitrary radii.

## Sampling the light sites

A site y is heavy if at least J centres w∈W have |y−w|≥min(d,e). Each of the K top distances at descending rank i (0≤i<K) has unordered multiplicity at most (4i+1)n. Consequently all such oriented incidences total ≤2(2K²−K)n≤4K²n and the heavy set H satisfies |H|≤4K²n/J. Its d/e-incidences lie in W∪H. Rank cannot increase on restriction, so for each value its ordered multiplicity in this subset is at most 2(4K−3)(c+|H|). The heavy contribution is at most 16K(c+4K²n/J).

Assign each of the c centres an independent uniform label in an alphabet of size 4J. Label zero selects a disk of radius d; label one selects radius e; all other labels discard the centre. For light y let m(y) count its incident centres at d or e. Fix two distinct hits at y. With probability (4J)⁻² both receive their matching labels. Given that event, at most J−1 other centres could have distance ≥min(d,e); the chance any of them is selected is at most 2(J−1)/(4J)<1/2, by a union bound. Hence with probability ≥1/(32J²) both matched disks are tight and all other selected disks contain y strictly. Events of this kind for different hit-pairs at the same y are disjoint, since the two tight disks are uniquely determined.

The expected number of selected disks is c/(2J). Each labelled outcome has at most twice its number of disks as qualifying boundary witnesses. Taking expectations gives

    Σ_{y light} binom(m(y),2) ≤ 32Jc.

Now m≤1+binom(m,2), including m=0. Add the heavy bound to obtain the displayed inequality. This expectation is only an average on a finite product; it uses no independence assumption about A or its configurations.

## Uniform excess bound for every upper-ranked palette

The heavy count can be localized to obtain a stronger conclusion independent of n. Let P comprise q distinct positive lengths among the largest K, with 1≤q≤K, and write m(y) for the number of its neighbours in W. Fix J=8K² and call y heavy if it has at least J neighbours in W at one of the full top K distances. All these edges lie in W∪H. Ranks persist under restriction. Counting ordered incidences of all top-K rows in W∪H costs at most 2(2K²−K)(c+|H|). Thus

    J|H| ≤ 4K²(c+|H|),  and so  |H|≤c.

On H count just the prescribed q rows. Each row costs at most 2(4K−3)(c+|H|) ordered incidences. In particular all heavy hits together total at most 16Kq c.

For light sites now use an alphabet of 2qJ labels with one distinguished label for each selected radius. A specific hit-pair receives its two matching labels with probability (2qJ)⁻². Conditionally, the chance of any other site among fewer than J potential blockers being selected is at most (J−1)/(2J); all other distances are strictly smaller than every selected radius. The same disk bound and disjoint-pair count therefore imply

    Σ_light binom(m(y),2) ≤ 8q² J c.

Combining with the heavy bound gives the uniform excess estimate

    Σ_{y∈A} max(0,m(y)−1) ≤ (64q²K² + 16qK)c.

In particular, for every two distinct upper-K lengths,

    I ≤ #{y∈A : m(y)>0} + (256K²+32K)c.

Use of the distinct numerical ranks is helpful for the identity 2(2K²−K); simply using a uniform row cap gives <8K², in which case J=16K² is a valid constant. This proof bounds incident edges to any prescribed set of centres W, not just hull or diameter sites.

A graph consequence is that if all edges of a subdivision of a simple graph with one internal vertex per edge lie at any q of the top K lengths, the number of branch vertices b and subdivided edges e obey e≤(64q²K²+16qK)b. Take W to be the branch vertices. Every internal vertex has two distinct neighbours in W, and all internal vertices are distinct. No assumptions on straightness of the two-edge paths are needed.

## Every shallowly exposed site is rich

Set R=|rareDistances(A)| and K=R+2. For a given site o, suppose deleting t other sites makes it exposed. If A realizes fewer than K distances, the canonical two-pin bound gives n≤2+2(R+1)². Otherwise among its top K select two distinct globally frequent d,e; together they contribute at least 2n+2 unordered pairs. Apply the excess inequality with W consisting of the t removed sites and o. Every edge touching W contributes at least one incidence, so their total is at most n+(256K²+32K)(t+1).

All remaining edges at either length have both endpoints in the one-pencil angular support B for the retained set, with |B|≤2K(1+R+H(o)); H(o) counts globally frequent distances pinned at o. The rank bound supplies at most 2(4K−3)|B| unordered pairs on B. Consequently, for every such o,

    n+2 ≤ (256K²+32K)(t+1) + 4(4K−3)K(1+R+H(o)).

If (t+1)≤n/[2(256K²+32K)], this forces H(o)≥(n+4)/[8(4K−3)K]−R−1. For bounded R, each site that can be exposed by deleting a sufficiently small fixed fraction of A has linearly many globally frequent pinned distances. Applying the first R+1 peel layers provides at least a positive R-dependent fraction of n such sites. The latter aggregate consequence also follows qualitatively by repeatedly applying the convex-polygon distinct-distances result to a large layer. The all-site deletion guarantee and uniform incidence estimate are stronger conclusions here.

This is a conventional proof. Statements about Lean verification must specify the checked file and theorem; the sample-counting and physical bounds above remain separately checked obligations.
