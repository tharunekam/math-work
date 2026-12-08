# Seven distinct host chords and one arbitrary additional squared distance

Let six distinct points on a circle form one of the 30 two-dimensional angular sections with exactly seven generic chord squares. Work on the open set where those seven values are pairwise distinct and nonzero. This argument tests for positive-dimensional families of configurations in which every old squared distance except possibly one is realized at a point with at least three neighbours. More than n edges at a distance in an n-point set forces such a point, by the handshake lemma.

A triple of noncollinear sites drawn on the circle of squared radius R about that point has side squares a,b,c. Its circumradius satisfies

    R(2ab+2bc+2ca-a²-b²-c²) = abc.

No triple of distinct points on a positive-radius real circle is collinear. The seven old squares are H. Write X for a possible further squared distance. Each required incidence therefore gives either one of the 84 unordered triples drawn entirely from H, or one of the following equations. Repeated entries are allowed.

* Three occurrences of X give X−3R=0.
* Two occurrences of X and an old side a give X²−4RX+Ra=0.
* One occurrence and two old sides a,b give R X²+[ab−2R(a+b)]X+R(a−b)²=0. When a=b the common factor X can be removed.

These equations require only squared distances that occur somewhere in the configuration. They allow triples that the six pins themselves do not realize. Work in the Laurent polynomial ring for a chart as described in `six-higher-eight-pin-curve-sieve.js`. For every candidate polynomial in X, exact monic synthetic division removes all factors X−a with a in H∪{0}. A positive fresh X cannot be one of those roots. If division leaves a constant, its leading coefficient is 1 or R, which is nonzero on this open set. This proves that discarding such a constant branch is safe.

For degree-one or degree-two surviving polynomials p=A X²+B X+C and q=D X²+E X+F, a common X implies

    (AF−DC)²−(AE−DB)(BF−EC)=0.

For two linear polynomials the necessary equation is BF−EC=0. The quadratic expression also supplies a necessary eliminant when exactly one polynomial is linear. All coefficients for the seed equations, as well as all divisions by forbidden X factors, are computed over the cyclotomic coefficient field in characteristic zero before making the finite-field test.

## Cover of the possibilities

If any old hue r has an old-side-only triangle, take its equation as a seed. Visit all seven choices of r and all 84 old triples. For every choice of a possible exceptional hue, impose every pair condition between the other required hues, excluding r. Two required hues k,l must either have an old-only triangle for k or l, or have a simultaneous fresh X. The latter requires the vanishing of one of the pair resultants. A union of those polynomials' roots is a relaxed necessary condition for k,l. The intersections for different pairs can choose different roots in X; relaxing this equality only adds geometric candidates. Two disjoint impossible pairs exclude the seed immediately because one exceptional hue cannot belong to both.

If no old hue has an old-only triangle, choose the two disjoint anchor pairs of hues (0,1) and (2,3). At least one pair consists entirely of required hues. For each pair enumerate every assignment of a positive-degree polynomial for each member, and take their characteristic-zero resultant as a seed. For each remaining hue k impose compatibility with both fixed polynomials through resultant root unions. Those two comparisons may independently choose possible polynomials for k, again a relaxation. Maintain the loci with zero failed hues and with at most one failed hue. If T is the current compatibility set, the update takes the intersection with T on the first locus, and the union of the old zero-failure locus with the intersection with T on the second. The empty locus at the end excludes the anchor assignment.

## Exact curve exclusion

For each seed, remove only the multiplicities of the forbidden old-square collision or zero components proven by logarithmic derivatives and exact cyclotomic polynomial arithmetic. The method and resultant degree-preservation argument are the same as for eight known chord squares. After specializing the other torus coordinate and the cyclotomic coefficient ring at the split prime 65521, test the two extreme coefficients of the seed. Failure rejects this specialization; successful tests retain the full degree and torus nonzero constant. Univariate gcds represent intersections, lcms represent unions. All implicit divisions of the seed by proved binomial components are checked for zero remainder. A generic zero seed is left unresolved. If a fresh-X resultant happens to vanish in a specialized test used as a necessary filter, its root union accepts every point of the initial seed. Neither operation falsely discards curves.

If F had a nondegenerate factor of positive degree in the retained variable over an algebraic closure of the Laurent parameter field, complete degree retention preserves a positive-degree factor after specialization. To see this without reducing unknown algebraic coefficients, normalize F to a monic polynomial after localizing the coefficient ring to invert its leading and trailing coefficients. Adjoin the finitely many algebraic coefficients of the common monic geometric factor and complementary factors. These coefficients are integral, being symmetric functions of roots of that monic polynomial. A prime over the chosen specialization exists by lying over; the two factors still have their degrees. Divisibility of all necessary tests by that factor persists. Conversely, an empty specialized root locus excludes every such common curve. The second projection handles curves constant in the first coordinate. Nonzero Jacobian assumptions are unnecessary. The denominator and monomial normalizations only use the nonzero torus coordinates, nonzero old squares, and the certified leading coefficients.

Run `node six-higher-seven-one-new-rank-grade.js INDEX` from this directory. The outputs under `six-higher-seven-rank-one/` retain each chart, projection and successful or rejected specialization. Each receipt covers all three seed cases. Intersection across different test specializations is only used on the identity of the original seed assignment, never on numerical root labels. The eight-chord proof and this seven-chord proof concern positive-dimensional components. Isolated algebraic phase pairs and specializations with fewer than seven distinct host squares require their own tests.

For a real configuration surviving a finite host locus, each other site's spokes to the six pins contain at most two fresh-X spokes unless that site is the host center: two distinct circles meet in at most two points. The center is already determined by the pins. Every other site has at least four old spokes, and three distinct host-circle pins are noncollinear. Subtracting their squared-distance equations is an invertible two-by-two linear system, so each site belongs to a finite algebraic list over the host. The same finiteness holds if all seven realized squares are old.
