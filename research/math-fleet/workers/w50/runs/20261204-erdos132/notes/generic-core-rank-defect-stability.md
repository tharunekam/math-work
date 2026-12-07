# Distance spectra near full shape rank

Let A have n≥2 planar sites and absolute shape rank d, the transcendence degree over Q of its normalized squared-distance field. Set c=2n−4−d. Write E=n(n−1)/2, D for the number of distinct positive distances, R for the number attained on at most n unordered pairs and F=D−R. Then

    E−D ≤ c²,             nF ≤ E−D.

In particular R≥E−(1+1/n)c². For rank defect c=o(n) the exceptional O(c²) unordered pairs, up to the indicated bookkeeping of labels, are negligible even on the full quadratic scale of all edges. For fixed c the number of losses in the distance palette is bounded independently of n, and every distance becomes rare for sufficiently large n. The bound is uniform over n; small n or large c may make it numerically weak. It concerns ordinary transcendence degree. It does not require a bound on the algebraic degrees of the dependent coordinates.

## Choosing the generic core

Normalize a pair of sites to (0,0),(1,0). Greedily append points with two algebraically independent additional coordinates until no such point remains. With h retained sites, k=n−h, all 2h−4 free core coordinates are algebraically independent. Each subsequent site adds at most one to the transcendence degree, so d≤2h−4+k and k≤c. The core's O=binom(h,2) positive squared labels are all different.

One may equivalently represent the core with all 2h unnormalized coordinates algebraically independent: choose independent real parameters for a translation and the two real components of a nonzero complex similarity multiplier over the field of the initial whole configuration. The normalized coordinates and all four parameters are rational functions of the ambient core coordinates, since its two labeled anchors recover the translation and multiplier explicitly. Changing similarities preserves distance equality patterns.

## Two observers

For any two distinct ambient sites p,q, let S(p) and S(q) be the squared-distance palettes of their spokes to the core. The coordinates of p,q cost at most four transcendence parameters. Given their coordinates and all the labels in S(p)∪S(q), each core site is algebraic by the explicit two-circle intersection formula. The generic core field has transcendence degree 2h, so

    |S(p)∪S(q)|≥2h−4,                 |S(p)∩S(q)|≤4.

No general position assumption is made on the observers. The value zero, if present, can be retained. We apply this bound to distinct points outside the core.

## One outsider and the old spectrum

For every p outside a generic core, at least h−2 different spokes to the core are new relative to the entire core palette. We give a short, finite certificate valid for all h. At a new-value class of multiplicity s count s−1 losses; an old spoke counts as one loss regardless of whether its length repeats. If there were three losses, select three of them and group by the number 0,1,2,3 which are old spokes. For each new class select edges of a tree joining its equal spokes, up to the required number. Pins of old spokes and pins of selected new classes are disjoint.

With three old spokes, rename their pins 0,1,2. The three specified old squared distances come from pairs among at most six additional core sites. Thus at most nine sites are involved. For each assignment of these pairs, the necessary Gram determinant is a rational polynomial in the core coordinates. A vanishing at a generic core makes it identically zero, so it must vanish at any concrete nine-point specialization. Relabel unused coordinates arbitrarily when fewer sites are present. At the fixed integral specialization below, distinct old edges have distinct squared lengths. The only label triples making the determinant zero are the triples of old edges incident to one common core vertex. It follows that a physical p giving the same indexed triple as that existing vertex must equal that vertex, since the three core pins are noncollinear. Such a p is excluded. This also proves the independent bound that at most two old spokes can occur.

With two old spokes and one new collision, choose pins 0,1 for the old spokes and 2,3 for the equal new pair. Subtracting the first two circle equations gives a line; equality at 2,3 gives another line. At the chosen specialization the two lines have independent normals. Their homogeneous Cramer coordinates inserted in the first circle give a polynomial necessary for a solution, including for degenerate determinant values at any other specialization (multiply by the square of the determinant). The 36² choices of old labels all fail at the fixed specialization.

With one old spoke and two independent new collisions, choose 0 for the old pin. Up to relabeling the two bisectors come from the pairs (1,2),(1,3) or (1,2),(3,4). The specializations of the two lines again have independent normals. Testing the known old circle eliminates all 2·36 possibilities.

With three new collisions, choose the collision edges as a forest inside their equal-value classes. There are three partitions of three losses. A fourfold equality uses the pairs (0,1),(0,2),(0,3). A triple plus a double uses (0,1),(0,2),(3,4). Three doubles use (0,1),(2,3),(4,5). The three line determinants are nonzero for each tested incidence system. Degenerate interactions among unused vertices cannot affect any of these necessary polynomials.

The fixed ordered sample is (11,21),(38,62),(86,101),(134,179),(229,281),(331,419),(499,587),(701,797),(919,1013). The transcript has 46,656 three-circle tests and six genuine vertex triples; 1,296 two-circle/one-line obstructions; 72 one-circle/two-line obstructions; and three three-line obstructions. The Python source independently reconstructs all entries using signed integers. The pure Init source checks the same formulas using ordinary definitional reduction. Its finite theorem does not by itself assert a complete Lean proof of generic specialization, physical incidence or the global corollary.

## Counting

Writing U_i=S(p_i) minus the old palette, we have |U_i|≥h−2 and |U_i∩U_j|≤4. Adding the old palette to their union and using the first two terms of inclusion–exclusion gives D≥binom(h,2)+k(h−2)−4 binom(k,2). Edges between outsiders may also supply new labels and need not be counted. Subtraction from E=binom(h,2)+kh+binom(k,2) gives the preliminary bound 5 binom(k,2)+2k. The next argument improves it to c². Every frequent distance contributes at least n of the total E−D incidences in excess of one per label.

For k=1 the geometric analysis yields the stronger direct fact D≥binom(n,2)−2. If c=1 the separate exact odd-shape-rank theorem improves this to binom(n,2)−1. The two-loss one-outlier bound itself is attained by a generic core plus its three-pin circumcenter (h≥3); its three equal spokes supply two losses, and the estimate forbids others.

## Relation to prior work

Generic reconstruction by unlabeled trilateration is studied by Gkioulekas, Gortler, Theran and Zickler in [Trilateration Using Unlabeled Path or Loop Lengths](https://doi.org/10.1007/s00454-023-00605-x). The explicit specialization here includes repeated assigned old labels and mixed old/new equality patterns, and supplies a finite input suitable for an ordinary kernel. The quadratic rank-defect estimate uses both the one-observer certificate and the two-observer field count.

## Using the complete positive-cost subset

Separate the additional sites into b rank-one retained sites Y and z sites of rank zero over the retained tower. Then c=b+2z. The complete positive-cost subset S=C∪Y has at least binom(h+b,2)−b labels, by the distinct-bisectors tower in section 7 of notes/exact-distance-labels-by-shape-rank.md. For each of the z remaining sites q let W_q consist of its squared spokes to C excluding the entire old core palette. Their union has at least z(h−2)−4 binom(z,2) labels. To bound the intersection of that *whole union* with the spectrum of S, the Y→C rows account for at most 4bz by pairwise intersection, and all internal Y edges together contribute at most binom(b,2). In particular the internal Y allowance is counted only once in total. Adding those palette lower bounds and subtracting the overlap yields

    E−D ≤ B := b+2z + 5 binom(z,2) + 5bz + binom(b,2).

The exact identity 2(c²−B)=(b−z)(b−z−1)+2z² is nonnegative for every pair of nonnegative integers b,z, even when b<z. This proves the headline bound. There is a quantitative improvement: a retained single point Y_i has relative rank at least one over C. Thus the two-spoke reconstruction for the observers Y_i,q must recover a field of rank at least 2h+1, and their palettes intersect in at most three. Consequently E−D≤B−bz. Completing a square gives 56(E−D)≤44c²+4c+9. The simpler c² bound suffices for many uses.

## Uniform multiplicity and quadratic sharpness in order

For c=o(n^(3/4)), in fact every label is rare. For a generic core, no four distinct sites are cocircular. Moreover any two different triples have different circumradii: fixing the second triple and the shared sites, varying a vertex unique to the first triple makes its circumradius nonconstant. One may, for example, vary it arbitrarily far from the other two sites; any containing circle has radius at least half its separation from either fixed site. The algebraic formula for the circumradius shows the equality cuts out a proper polynomial condition, which is excluded by genericity. It follows that for a fixed nonold radius at most one of the k outsiders can see three core sites at that radius. The other outsiders see at most two. At an old radius the core contributes one pair and each observer has at most two old spokes, by the certificate. Every remaining pair is internal to the k outsiders. With U(k) the maximum unit-distance count on k points, rescaling gives the uniform estimate

    multiplicity(d) ≤ 2k+1+U(k) ≤ 2c+1+U(c).

The upper bound U(k)=O(k^(4/3)) is Corollary 2 of Spencer, Szemerédi and Trotter, [Unit distances in the Euclidean plane](https://trotter.math.gatech.edu/papers/44.pdf). Even dropping the finite old-spoke test, absence of four cocircular core points gives 1+3k+U(k) and the same asymptotic threshold. When n>2k every frequent label must receive at least n−2k edges solely among the outsiders. Thus (n−2k)F≤binom(k,2), strengthening the earlier global frequency bound in that range.

Quadratic order in c in the palette-deficit estimate cannot be removed. Keep h≥k+2 generic core sites, take two fixed anchors as (0,0),(1,0), and add the reflections (x_i,−y_i) of k different other core sites. No rank is added, so c=2k. Every pair of reflected sites repeats its original distance. Each of their 2k spokes to the two anchors repeats the corresponding original spoke. For each pair i≠j of reflected indices the cross-pairs (reflection of i,j) and (reflection of j,i) agree. Mark one pair from every such pair, all reflected-reflected pairs, and all reflected-anchor pairs. All the marked edges match unmarked ones. The total deficit is therefore at least 2binom(k,2)+2k=k(k+1). It is exactly that amount: among generic free nonanchor coordinates, the old square for i≠j has y-monomial −2y_i y_j, and the mixed square has +2y_i y_j; vertex support identifies the unordered pair. A reflected site's square to its own counterpart is 4y_i² with a unique one-site support, and the two labels to the anchors are distinguished by their x-linear term. Thus c²/4+c/2 losses are attained for arbitrarily large n at each even c>0. The multiplicities in this example are at most two.
