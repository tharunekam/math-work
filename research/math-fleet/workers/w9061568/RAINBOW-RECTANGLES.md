# Four separated point classes forced by positive four-line density

Let S be n points in the real affine plane, with at most four points on a line. Write t₄ for the number of distinct lines through four points of S. Suppose t₄ ≥ δn², for fixed δ>0 and sufficiently large n. There are three parallel cuts splitting the plane into four ordered strips and a family of four-point lines with the following properties.

* Every line of the family meets S in one point from each strip, in strip order. Every point used by the family belongs to at least κn lines of the same family, where κ=δ⁴/256.
* For each fixed positive integer s one can choose s points from each of the first three strips and at least c(δ,s)n points from the fourth. Each pair from different chosen parts spans a different line of the family. The 3s points in the first three strips are in general position. On each supporting line, the two additional points belong to the two missing strips. In particular, the line through a chosen point in strip 1 and a chosen point in strip 4 has one original point from strip 2 and another from strip 3 in its open segment.
* There is also a growing version. For every fixed 0<η<1/2, three of the four strips contain at least c(δ,η) log n selected points each, and the remaining strip contains at least n^(1−η). All interpart supports are distinct. The logarithmic parts are together in general position, and the large part contains a subset of size at least n^(1/2−η) which is in general position together with all three logarithmic parts. In this version the identity of the large strip may depend on S.

Here and below general position means that no three of the selected points are collinear. Strip order means the order of a common linear functional. This is a consequence for every fixed fourfold density. It does not establish the registered little-o bound.

## Choosing strips and retaining frequently used points

Choose a real linear functional taking distinct values on S, and rank the points from 1 to n. Put h=⌊δn/2⌋. At most hn unordered pairs of points have rank difference at most h. A pair determines its line, so at most hn of the four-point lines contain any such pair. At least δn²/2 four-point lines remain. The four ranked points of each of these lines have three consecutive gaps of more than h ranks each.

Draw three independent cuts uniformly from the n−1 gaps of the global ordering. The probability that cut j falls into the j-th consecutive gap on a particular remaining four-point line, for j=1,2,3, is at least (h/(n−1))³. For n≥4/δ, h≥δn/4. The expected number of lines meeting all three ordered cut conditions is at least δ⁴n²/128. Choose a triple attaining at least this many. The cuts occur in increasing order, since they succeeded on at least one line. Put each cut strictly between its two consecutive global functional values. Every counted line now has one point in each of the four resulting parallel strips.

Whenever a point still meets fewer than κn surviving lines, discard that point and those lines. At most n points are discarded, costing at most κn² lines. At least κn² lines survive, and each surviving point belongs to at least κn surviving lines. Equivalently, the surviving four-uniform hypergraph has positive minimum degree at least κn on its support.

On S build a graph G by inserting all six edges of every surviving four-point line. Unused points are isolated. Every edge joins different strips. Every inserted complete graph on four vertices is edge-disjoint from the others, because a pair determines a unique supporting line. Making G free of four-cliques therefore costs at least κn² edge deletions. By graph removal, there is γ=γ(κ)>0 such that G contains at least γn⁴ unordered four-cliques, for all sufficiently large n. Each clique has one vertex from each strip, so its strip-ordered tuple counts it exactly once. Choose 0<γ≤1/2. [Fox, *A new proof of the graph removal lemma*, Annals of Mathematics 174 (2011)](https://doi.org/10.4007/annals.2011.174.1.17).

## Fixed small parts and a linear fourth part

Choose vertices independently and uniformly from the entire n-point set, and enforce the specified strip of each vertex in the event being counted. The probability of a strip-ordered four-clique is at least γ. Replace the vertex of the first strip by s independent copies, requiring every copy to have its original neighbors. Conditional on all other vertices, the success probability is fˢ, where f is the one-vertex conditional success probability (taken as zero when the conditions on the other vertices fail). Jensen's inequality gives E[fˢ]≥E[f]ˢ. Repeat for strips 2 and 3. The probability of obtaining all edges of the complete four-partite graph with part sizes s,s,s,1 is at least γ^(s³). Repeated draws within a part are allowed in this calculation.

Write a=3s. Among the a anchors, the probability of a repeated point is at most binom(a,2)/n. For each specified triple of anchor positions, once its first two distinct points are fixed, at most two further distinct points of S lie on their line. Thus the probability of a repeated point or a collinear triple of distinct points is at most B/n, where B=binom(a,2)+2binom(a,3). The joint probability of success and good anchors is at least γ^(s³)−B/n. Averaging over the anchors gives some a anchors in general position with all required cross edges and at least nγ^(s³)−B common neighbors in strip 4.

Delete all fourth-part points on a line joining two anchors. At most 2binom(a,2) points are deleted. A supporting line carrying a cross edge contains exactly one point from each strip, so it can never contain two fourth-part points. After the deletions, no supporting line contains any third selected point. Consequently two different cross pairs always span different four-point lines. The reservoir has size at least

    n γ^(s³) − 3 binom(3s,2) − 2 binom(3s,3).

In particular one may take c(δ,s)=γ^(s³)/2 for sufficiently large n. The same argument gives a linear reservoir in any prescribed one of the four strips, one choice at a time.

## Logarithmic parts with a polynomial fourth part

A sparsely sampled induced graph preserves many four-cliques while its vertices can be placed in general position. This concerns the vertices of the graph G. The supporting four-point lines and their completion witnesses continue to refer to the entire original S.

Take a uniformly chosen M-element subset U of S with M=⌊√n/20⌋. Delete from U every point lying on a collinear triple of U, and call the remainder U₀. There are O(n²) collinear triples in S because each pair has at most two completions. Hence at most O(n³) of the original four-cliques contain a collinear triple. For large n at least γn⁴/2 original four-cliques are in general position. Condition on the inclusion of any one such clique F in U. At most 12 other points complete a collinear triple with two vertices of F. For each x in F there are at most n−1 pairs of other points that make a collinear triple with x: distribute them over the lines through x and use binom(d,2)≤d for d≤3. Writing q=M/(n−4), the chance that any vertex of F is deleted is at most 12q+4(n−1)q², which is less than 1/2 for large n. Since the inclusion probability of F is (M)₄/(n)₄, the expected number of four-cliques in G[U₀] is at least c₀M⁴ for some c₀=c₀(δ)>0. Here (z)₄=z(z−1)(z−2)(z−3).

We also require a property of U to enlarge the fourth part back in S. For every set A of at most 3 log n anchors and every strip, let W consist of their common neighbors in that strip in G. Simultaneously for all such W of size at most 2n^(1−η), with probability 1−o(1),

    |W ∩ U| < b,    b=⌈n^(1/2−η/2)⌉.

Indeed the number of choices of W is at most exp(O((log n)²)). For fixed W the probability of at least b sampled points from W is at most binom(|W|,b)(M/n)^b ≤ (e|W|M/(nb))^b, by the union bound over b-subsets. Here the last base is O(n^(−η/2)), which handles the union over all W. On the exceptional event even M⁴ bounds the number of cliques, so for large n there is a sample meeting this common-neighbor condition and having at least c₀M⁴/2 cliques in G[U₀].

Set m=|U₀|. The clique count gives m≥(c₀/2)^(1/4)M. Choose c>0 with c≤min(1/4,c₀/2) and c³<η/2. Nikiforov's clique theorem gives a complete four-partite subgraph of G[U₀] with three parts of size ⌊c⁴ log m⌋ and a fourth of size greater than m^(1−c³). All four parts are nonempty for large n. Since vertices in a given strip have no edges, each strip occurs in only one part and the four parts occupy four distinct strips. The large part has more than b vertices for sufficiently large n, since m is comparable to √n and c³<η/2. All these vertices together with the anchors are in general position. [Nikiforov, *Graphs with many r-cliques have large complete r-partite subgraphs*, Bulletin of the London Mathematical Society 40 (2008)](https://doi.org/10.1112/blms/bdm093).

Take W to be the original common neighbors of the three logarithmic parts in the large part's strip. There are at most 3 log n anchors, and |W∩U|≥b. The uniform sampling condition implies |W|>2n^(1−η). Discard at most 2binom(3⌊c⁴ log m⌋,2) points on lines between anchors. At least n^(1−η) fourth-part vertices remain. None of the general-position fourth-part witnesses from U₀ is discarded. The same separate-strip argument as above proves all cross supports distinct. This proves the growing statement.

## A rational realization with private completion points

The selected four-partite geometry alone admits large configurations with few four-point lines. Take four disjoint open vertical strips with rational boundary coordinates, in order. Choose finite sets of rational points of sizes s,s,s,t, one set in each strip, with their entire union in general position. Sequential choice works since finitely many pair lines cannot cover an open strip. There are E=3s²+3st interpart pairs, and their E supporting lines are different. None is vertical.

On each designated line add one new rational point in each of its two missing strips. At each insertion, avoid all lines determined by pairs of existing points other than the designated line. This excludes finitely many points on a rational line, leaving infinitely many rational choices in the required open strip. All initial points have already been chosen, so this also avoids every other designated line. Induction shows that the resulting N=3s+t+2E points have exactly E four-point lines, no other three-point incidences outside these lines, and no five collinear points.

For fixed s, the fourth part has size proportional to N. Taking, for example, s=⌊log t⌋ gives logarithmic small parts and t of order N/log N. In both cases E≤N/2. Every added point belongs to just one four-point line. Thus these examples realize the extracted geometry, while the global minimum-degree conclusion for an assumed positive density forces each completion point to participate in linearly many other incidences. A contradiction for general real configurations would need to use this reuse or another feature beyond the existence of one selected four-partite configuration. No Lean proof of the registered target is asserted.

## Near-quadratic examples survive the separation and degree conditions

The cut-and-deletion calculation has explicit dependence on δ and needs no graph removal. Apply it to the real constructions of Solymosi and Stojaković for four collinear points. Along their sequence of n, there is an absolute C such that the original four-line density is at least exp(−C√log n). The size hypothesis n≥4/δ holds for this choice of δ once n is large. Hence there are genuine real examples in four ordered strips with at least

    n² exp(−4C√log n)/256

surviving lines, and every point on those lines lies on at least n exp(−4C√log n)/256 surviving lines. Restricting to the surviving points preserves all four-point supports and the global no-five condition. These examples quantify how close to linear the witness reuse can be while the conjectured little-o bound is still possible. No fixed polynomial saving in the number of four-strip lines, or analogous fixed polynomial ceiling on minimum line degree, can hold. This use concerns the explicit first part of the extraction; the fixed-density removal constant γ is not invoked for the varying densities. [Solymosi and Stojaković, *Many Collinear k-Tuples with no k+1 Collinear Points*, Discrete & Computational Geometry 50 (2013)](https://doi.org/10.1007/s00454-013-9526-9).
