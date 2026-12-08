# Two rare distances on every stable-F25 support with at most four extra sites

Let S be a finite set of n≥5 distinct Euclidean points whose coordinate field admits a conjugation-stable place above five with residue F25, on which physical conjugation induces Frobenius. Normalize to integral coordinates with at least one unit difference. Let s count distinct residue digits. **If n−s≤4, at least two positive distances occur on at least one and at most n unordered pairs.** The statement allows equilateral triangles and arbitrary absolute ramification and covers the entire range of such charts through n=29.

THREE-EXTRA-ALL.md proves n−s≤3. Suppose n=s+4. The unrestricted theorem for n≤10 handles the smallest cases. Under the contrary assumption that the diameter is the unique rare length, the same-digit distance group has at most ten pairs and is disjoint from all cross lengths by valuation. Thus every same-digit pair has the diameter length. Four planar sites cannot be mutually equidistant, and a diameter triangle cannot coexist with another disjoint diameter edge. The only remaining arrangement has four different doubled digits (with four equal diameter segments) and s−4 singleton digits. Every cross length must occur at least s+5 times.

FOUR-EXTRA-TWENTY.md and four-extra-projections.json settle every s≤20. The same exact enumeration bounds the physical bank quota by three in every surviving placement for s≥21. The general nonzero affine tangent obstruction of NINETEEN-AFFINE-PHASES.md therefore applies to every representative chart below.

## Twenty-one and twenty-two occupied digits

The first-variation and abundance tests leave 3 marked/support placements for s=21, and 751 for s=22, among support orbits. For each, pick one representative per digit. Normalize a representative edge in a minimum-quota bank to 0,1 by an actual Euclidean similarity. Transform its support, its four marked digits and all four bank quotas together. Deduplicating fixed supports, ordered quotas and the four additional-edge counts gives two support/quota groups for s=21 and twenty-three for s=22.

For each allowed normalized ring or nonaffine tangent clique on that exact support, compute the observed representative code frequencies f_1,...,f_b in each bank. If that bank had m true hues, choose positive integers g_i summing to m. At least Σ_i max(0,(s+5)g_i−f_i) extra incidences are required in addition to the representatives. This remains a valid upper relaxation on feasibility if a true hue is absent on the representatives: associate it to any existing observed code, making m the total number of true hues; all incidences of that absent hue have to be drawn from the additional-edge supply. The test minimizes this lower bound over all allocations g_i and compares it to the exact additional-edge budget of the marked placement. Every bank on ≥20 digits needs at least two actual lengths, and a repeated digit on these supports requires at least nine cross lengths in total.

There are 1,175 ring visits at s=21 and 82,657 at s=22. None can fund the required hues. No nonaffine tangent clique occurs at either size. The middle chart counts and the portfolio numbers per budget are in four-extra-receipt.json.

## Selecting the common scale for all sites

For s≥23 use all three allowed code slots in each of the four nonzero banks. In the completed local chart use j²=−2 with conjugation j↦−j to write sites in real coordinates A+jB. The standard lifts of their digits are x,y∈{0,...,4}. Fix the physical representatives at normalized coordinates 0 and 1 using two singleton anchors.

If all errors A−x and B−y have valuation at least e=v(5), take the ring chart of SEVENTEEN-DIGIT-LIFTS.md with scale k=e. Otherwise set k to the smallest valuation of any nonzero error among **all** sites and take the tangent chart using a real error of valuation k. The fact that the full configuration is used ensures that the common valuation g of the four diameter differences satisfies g≥k. Every true squared cross length then determines its code in this single chart, including those involving the extra sites. In the nontrivial tangent case at least one site moves; choose representatives including that site. The normalized anchors are singleton. The resulting nonzero representative motion must be nonaffine by the nineteen-digit theorem.

With zero, one or two missing residue digits there is one support orbit for each size under translation and nonzero field scaling. In a fixed support representative pick five mutually disjoint candidate anchor pairs. At most four of these meet a marked digit, so some pair consists of singletons. For each pair move its endpoints to 0,1; reflection can conjugate the resulting support. The finite checker groups pairs with equal resulting supports and chooses disjoint pairs until ten distinct anchor endpoints are covered. There are two normalized supports needed at s=23, one at s=24 and one at s=25. Their precise missing digits and all five pairs are in the receipt.

## Two tests at this common scale

If g>k, both endpoints at a marked digit have exactly the same chart node. Pick four distinct nonanchor representatives as marked and weight them by two, every other digit by one. For each code its total cross-edge count is precisely the weighted sum over representative edges. If g=k, both endpoints at each marked digit have distinct corrections. Their correction differences have one common nonzero residue norm because all four physical diameter segments have exactly the same length, and the chart divisor is real. For each candidate clique and padded palette, enumerate every permissible alternative lift at every nonanchor digit. Require its edges to all other representatives to use that same palette. Choose alternatives at four different digits with a common difference norm and with mutually compatible cross codes. The resulting code frequencies are determined on all actual physical cross pairs.

In either case a nonempty code must receive at least s+5 occurrences, since it contains an actual abundant hue. Among its weighted edge count E, at most floor(E/(s+5)) distinct abundant hues can fit. Sum these bounds code by code in each bank, limiting the result to the three true hues available to that bank. Each bank requires ≥2 true hues. A repeated digit needs ≥9 true cross hues in total, strengthened to ≥11 at s=25 by TWENTY-FIVE-ELEVEN-LENGTHS.md (the sharp eleven-length proof in this directory).

| s | Chart | Visits | Deep-grade candidates before exact weighting | Equal-grade candidates with four positions | Survivors |
|---:|:---|---:|---:|---:|---:|
|23|ring|126,538|0|112,622|0|
|23|nonaffine tangent|4,224|40|2,880|0|
|24|ring|70,992|0|64,094|0|
|24|nonaffine tangent|2,216|8|1,696|0|
|25|ring|79,500|0|72,850|0|
|25|nonaffine tangent|2,360|0|1,856|0|

The clique search enumerates any physical representative placement in at least one padded palette; repeated visits have no effect on the conclusion. The exact finite programs and replay commands, including source commits, are in four-extra-receipt.json. The complete field theorem is an ordinary proof with finite computation and has not been kernel-verified in Lean.
