# Two apices on a perpendicular bisector are necessary for every finite counterexample

Let a finite metric space have n≥5 points. If at most one of its k realized nonzero distances has multiplicity at most n among unordered pairs, there are distinct a,b and two distinct sites p,q equidistant from a and b. In the real plane these four sites have normalized coordinates (−1,0),(1,0),(0,u),(0,v) with u≠v. The base line need not separate the two apices. This reduction imposes no upper bound on n or k.

Write N=n(n−1)/2. For each site x and realized color c write d(x,c) for its number of c-neighbors, and m(c) for its unordered-pair multiplicity. The number I of isosceles triples with a specified apex and unordered base is the sum of binomial(d(x,c),2) over all sites and colors. If no base has two apices, I≤N. Since all row sums are n−1 and all column sums are 2m(c), expanding the square gives the exact identity

    I − N = n(n−1−2k) + (1/2) sum over x,c of (d(x,c)−2)².

At most one rare color implies N≥(k−1)(n+1)+1, equivalently k≤floor(n/2). This follows by designating one realized color and bounding all others below by n+1; if all colors are frequent, any one can be designated.

If n≥2k+2, the first term is positive. If n=2k+1, all colors cannot have multiplicity n since k≥2 in this equality case and at most one is rare. So at least one local degree differs from two and the squared term is positive. More quantitatively, the k−1 frequent columns each have surplus m(c)−n≥1, and their combined surplus balances the sole rare column's deficit. Since every integer z satisfies z²≥|z|, the variance sum is at least 4(k−1). Thus I−N≥2(k−1)=n−3.

If n=2k, equality holds in the palette budget: the single rare color has one edge and each other color has exactly n+1. In the rare column the two endpoints have degree one and all other vertices degree zero. This column contributes 4n−6 to the variance. Each of the k−1 other columns contributes at least two, by its degree sum 2n+2. Thus I−N≥(3n−8)/2>0. This finishes all cases.

## Several witnesses in the residual planar problem

Let n=17,...,21 and k≤8. For n≥18 we have d(d−1)/2≥2d−3 for every nonnegative integer d. Thus I−N≥3n(n−1−2k)/2, giving respective lower bounds 27,57,90,126 on the excess at n=18,19,20,21. At n=17, if rarity fails, the preceding bounds give excess at least 14 (also when k<8, by the same 2d−3 inequality). With at most three collinear points, any base has at most three possible apices on its perpendicular bisector, so at least ceil((I−N)/2) different bases have two or more apices. These are at least 7,14,29,45,63 distinct bases respectively.

At order 2k+1, the only alternative to a repeated-apex base is that every local color degree is two. In the plane the squared-distance sums to every site are then equal; hence all sites lie on a common circle about their centroid. It follows that every set of at least 17 sites and at most eight lengths with no five concyclic sites contains such a four-point frame, even without a rarity premise. At order 21 removing all four sites of one frame leaves 17 points of the same palette bound. Thus two site-disjoint frames are necessary there. This reduction is an ordinary double-counting theorem, independent of the number-field or computational exclusions in the other research folders.
