# A proper extension for n−1 pairs

Let P be the pair supports in a linear family on n≥8 points. Fix an injective n-coloring of the heavy supports H, all of size at least three. Write L(e) for a pair's available colors, d(x) for its pair degree and b(x) for the number of heavy supports through x. A common blocker of an edge family meets every edge exactly once; its color is absent from the union of their lists. The supporting counts appear in [GlobalPairLists.md](GlobalPairLists.md).

## The elementary n−1 argument

Every fixed heavy coloring extends to a proper coloring of the pairs if |P|≤n−1. For at most n−2 pairs use the distinct representatives from the earlier counting argument (valid already for n≥7). If there are n−1 pairs and no distinct representatives, Hall can fail only on all of P, whose list union then misses at least two colors. These belong to two distinct common heavy blockers B and C.

The edges consist of a bipartite crossing graph between B∖C and C∖B and a possible star joining the common point of B and C to points outside B∪C. The two parts share no vertices. If there is a spoke, the crossing graph has at most n−2 edges and hence has distinct representatives. The star has its own distinct representatives by the two-spoke union bound and the nonempty singleton lists. Thus only the all-crossing case remains.

For each crossing xy, linearity gives 2|L(xy)|≥d(x)+d(y)+|B|+|C|−4, since B and C contribute their excess sizes over three in the two pencils. Each endpoint degree is bounded by the opposite side size. Therefore |L(xy)|≥max(d(x),d(y)).

There must be disjoint pairs e,f sharing an available color k. Otherwise the pairs eligible for any one color form a star or are empty: they are pairwise intersecting and the bipartite graph has no triangle. Give each incidence (edge a, allowed color j) weight 1/|L(a)|. Each edge contributes one. For a color eligible only on a star centered at u, every participating list has size at least d(u), so this color contributes at most one. B and C contribute no available colors. This would force |P|≤n−2.

Set S=P∖{e,f}, of size n−3. Every nonempty proper T⊊S has at least |T|+1 available colors in its list union. For a star of at least two edges, its center u is in B or C, so b(u)≥1 and the two-spoke union contains at least n−b(u)−1≥d(u)+1 colors. A singleton has at least two colors. For a nonstar with two disjoint edges, there are at most four blockers, giving the strict bound when |T|≤n−5. At |T|=n−4≥4 the four-transversal classification gives at most three blockers. A triangle has no blocker.

If S also has at least |S|+1 union colors, remove k from all its lists. Hall's condition persists, and distinct representatives on S can be combined with color k on both e and f. Otherwise S has exactly n−3 union colors, since it already satisfies Hall. A third common blocker D of S exists in addition to B,C. It misses both e and f: meeting either would give three blockers on n−2 pairs, contrary to the three-blocker count. The color of D is therefore available on both e and f, and is absent from every list on S. Using this color twice and distinct representatives on S completes the extension.

## Two examples

* On six points indexed by the edges of K₄, take the four triples of edges incident to its four vertices as heavy supports. Use the three pairs of mutually opposite K₄ edges as pair supports. The heavy triples have distinct colors and every pair meets all four triples. The three pair lists are identical and have only two colors, so distinct representatives need not exist even for n−3 pairs at this order. As the pairs are disjoint, they are properly colored by a single available color.
* On thirteen points, take two disjoint six-point heavy supports. Choose twelve of the 36 crossing pairs and leave the thirteenth point unused. Each pair omits both heavy colors, so twelve distinct representatives cannot fit in the eleven remaining colors. Proper coloring is certified by the n−1 argument above.

## One common blocker at n pairs

The following mathematical observation gives a reusable color on two disjoint pairs. A proof extending it to a proper coloring of all n pairs is still needed.

Suppose |P|=n and B∈H meets every pair. All pairs cross from B to its complement. Assume no disjoint pairs share an available color, so every nonempty color-eligibility graph is a star. Consider each u∈B with d(u)≥4. A color available on at least two u-spokes is available only on u-spokes: any edge avoiding u that meets both spokes would join their two other endpoints, on the same side of the bipartition. These color sets are disjoint for distinct centers in B.

At least n−b(u)−1 colors are available on two or more u-spokes. The b(u) colors used at u are excluded. Among the remaining colors, one assigned to a heavy line D avoiding u can be available on at most one spoke only if D contains at least d(u)−1 of u's distinct neighbors. Two such heavy lines would share at least d(u)−2≥2 points. Unused palette colors are available on every u-spoke and enter the counted set. By 2b(u)+d(u)+1≤n, its size is at least d(u)+b(u), with b(u)≥1.

Remove all these high-center stars and their corresponding exclusive color sets. No remaining edge loses an allowed color. On each remaining edge xy, with x∈B, the original degrees satisfy d(x)≤3 and d(y)≤|B|. The surplus from B gives 2|L(xy)|≥d(x)+d(y)+|B|−1. Both endpoint degrees are at least one and |B|≥3, so |L(xy)|≥max(d(x),d(y)). The incidence-weight count above bounds the remaining edges by the remaining palette size, excluding the color of B. Adding the high-center edges back contributes d(u) per removed star, at most the number of its exclusive colors. It follows that |P|≤n−1, a contradiction. Thus a disjoint pair with a common available color exists. Tight Hall subfamilies after reserving that color at |P|=n are a separate obligation. This one-blocker argument is not formalized in Lean.
