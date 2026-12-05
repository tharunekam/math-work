# Increasing forward distances in a narrow strip

Let δ be the minimum separation of a finite n-point Euclidean set and let w bound its width in one direction. The following bounds are invariant under similarities. Use horizontal and vertical coordinates in which vertical differences are at most w.

## The sharp no-exception threshold

If 4w²<3δ², every realized length has at most n−1 unordered copies, and there are at least n−1 distinct rare lengths. For any distinct sites the absolute horizontal difference is at least h=√(δ²−w²)>δ/2. For p,x,y in strictly increasing horizontal order, write a=x₁−p₁ and b=y₁−x₁. The gain in squared horizontal distance from p is (a+b)²−a²=b(2a+b)≥3h²>w². The change of the squared vertical term is at worst −w², so |p−x|<|p−y|. Sort by horizontal coordinate. At each site other than the last, each length occurs for at most one later endpoint. The first site produces n−1 different lengths. An equilateral triangle at width w=√3 δ/2 has just one length, so strict inequality at this threshold is necessary. The candidate StripRarity.strip_rare formulates the sharp result with the upstream Euclidean pair count.

## Every fixed ratio below one

Suppose simply w<δ. The horizontal coordinates remain distinct, spaced at least h=√(δ²−w²)>0. On a circle of radius r≥δ about any site, points to its right in the strip span a horizontal interval of width at most r−√(r²−w²). Their vertical coordinates span at most w. Consequently the squared distance between any two such points is at most w²+(r−√(r²−w²))²=2r(r−√(r²−w²)). This is strictly less than δ² whenever r>δ²/(2h), by squaring the positive sides (if δ²≥2r² the same conclusion is immediate). Every length above that cutoff occurs at most once from each left endpoint, so every such realized length is rare. From the leftmost pin, at most ⌊δ²/(2h²)⌋ other sites lie within the cutoff radius, by horizontal spacing. Thus

    R ≥ n−1−⌊1/(2(1−(w/δ)²))⌋.

This implies R≥n−O_c(1) for w≤cδ with c<1 fixed.

## Robustness under deletion of an arbitrary exceptional set

Suppose m=n−k sites have an order in which each site's distances to later sites are pairwise distinct. An increasing chain in both coordinates has this property, as does a strictly self-expanding point sequence or a set meeting the sharp strip threshold. If h of the m−1 distinct lengths from the first core site become abundant in the full set, then their combined multiplicity within the core is at most

    Σ_{j=0}^{m−1} min(h,j) = h m − h(h+1)/2.

Indeed, the site with j later endpoints contributes at most min(h,j). The h abundant lengths require ≥h(n+1) pairs in total. There are exactly km+k(k−1)/2 pairs meeting the exceptional set. Hence

    h(k+1) + h(h+1)/2 ≤ km+k(k−1)/2,
    R ≥ n−k−1−h ≥ n−k−1−√(2kn).

In particular k=o(n) implies R≥(1−o(1))n. The pinned injectivity requirement is essential; weak self-expansion allowing tied distances does not establish it. The near-full-set estimate and the wider-strip cutoff are conventional deductions.
