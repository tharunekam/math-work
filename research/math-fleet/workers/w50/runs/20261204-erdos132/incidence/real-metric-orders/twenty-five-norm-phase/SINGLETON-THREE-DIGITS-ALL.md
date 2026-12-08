# Every singleton three-digit support, at every size

Let a planar configuration be partitioned as {a},B,C, with 1≤b=|B|≤c=|C|. Assume no positive distance inside B or C also occurs between different parts. If c≥5, there are at least two distinct positive distances occurring at most n=1+b+c times. This is a theorem about ordinary Euclidean geometry. The valuation is one way to guarantee its disjoint-palette hypothesis. In the stable F25 setting, the existing finite result for n−3≤35 also handles c<5 whenever n is in the conjecture's range. Thus all three-digit supports with a singleton are settled independently of their cardinality.

## Duplicating the singleton

The largest distance internal to any part is rare. In each digit containing this distance it is that digit's diameter, with at most the size of that digit many realizations by the planar diameter theorem. Call this length D. Assuming it is the only rare length, every other inner length and every cross length has at least L=n+1=b+c+2 pairs. In particular this holds for the largest cross length M.

Use two overlapping sets R=B∪{a} and S=C∪{a}. The nonzero R-to-S distances are precisely the original cross distances, counted once each. Consider the polygon conv(R)−conv(S). Its points lie in the closed disk of radius M since it is the convex hull of all differences. Each extremal length-M vector x−y is an exposed vertex, by its own supporting functional. No two distinct pairs give the same vector v: their two cross differences are v±w for some nonzero w, whose squared lengths sum to 2M²+2|w|², impossible. The polygon has at most h(R)+h(S) vertices, with h the number of extreme vertices; the exposed endpoints change only at the edge-normal directions of either summand. This also covers segment summands by assigning their two opposite normal directions. Hence

    n+1 ≤ count(M) ≤ h(R)+h(S) ≤ (b+1)+(c+1)=n+1.

Every site in R and in S is an extreme vertex. In particular both B and C are in convex position. The two-colour bound is that of Dumitrescu and Guha, DOI 10.7155/jgaa.00080; the full vertex-count chain gives the equality consequence used here.

## The inner colour count

Let K count positive inner lengths (including D), and E=binom(b,2)+binom(c,2). Then E≥(K−1)L+1. Altman's convex distance theorem gives K≥k=floor(c/2). In fact K=k: the convex quadratic E−kL in b is maximized on 1≤b≤c at 1 or c. For c=2k both endpoint values are −4k, and for c=2k+1 they are −3k and −2k. Therefore E<kL, prohibiting K≥k+1. The c-point digit realizes the entire inner palette. In each calculation below, T(b)=E−(k−1)L is the maximum possible total number of D pairs in both digits.

If c=2k with k≥3, then T(1)=3−2k and T(c−1)=2−k. Convexity excludes all b<c. With b=c, T(c)=2, and both convex 2k-site digits must use all k lengths by Altman. Thus each has exactly one D edge. Delete each endpoint in turn from one digit. Each remaining (2k−1)-set is convex with at most k−1 lengths, hence a regular (2k−1)-gon by Altman's odd equality case. These two polygons share 2k−2≥4 vertices, including three noncollinear points. Their common circle and a common vertex determine the very same regular polygon, contradicting the two different deleted endpoints.

If c=2k+1, the larger digit with k distances is itself regular, contributing c diameter pairs. For 1≤b<c the two endpoint bounds are T(1)=4−k and T(c−1)=k+3. When k≥3 they are both strictly below c. For k=2 and b≤3, T(b)≤3<c=5; when b=4, T(4)=5, yet the convex four-site digit also needs both inner hues, including D. For b=c, both digits are regular and contribute 2c=4k+2 diameter edges, above T(c)=2k+4 for every k≥2.

Altman's lower bound and odd equality characterization are stated together in the introduction of Fishburn, *Convex polygons with few intervertex distances*, DOI 10.1016/0925-7721(94)00020-V. No classification of even extremal polygons or low-distance nonconvex sets is used. The criterion recovers, in particular, the nine-inner-colour triples (1,18,20) and (1,19,19) at 36 extras without enumerating their nested splittings.