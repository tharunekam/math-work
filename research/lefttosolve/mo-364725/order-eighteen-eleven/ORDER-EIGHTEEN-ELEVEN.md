# Order eighteen: exclusion of degree-four coverage eleven

Ordinary mathematics conditional on the established physical incidence dictionary (especially f772a55fc10224edf58a630a95c3e4e3e13871c2 and 3d5a2dedc66c53a2dc3d13a5502728d569447f05). Not a kernel proof of the physical geometry or unrestricted MO-364725. Work under original generation 10, run mo364725-resume-20261206t0705z.

Fix a degree-four chamber F in an order-18 nonsingular physical square with minimum row and column degree three. Write I for its four selected ridge indices, N for the eight chosen one-external neighbors, c=11 for the number of covered outside rows. There are fourteen outside rows, nine extra columns, and three exceptional rows. As before, l,t,h count exceptional rows of external sizes one,two,at least three, A,B,H count extra chambers of these sizes, and e counts chosen-neighbor outside incidences. We have l+t+h=3, A+B+H=9, 16<=e and e+2A<=22+2l.

## Endpoint dictionary and high chambers

Every selected one-external row (omitted pair P, external label x) must meet at least one selected two-external chamber: it has at most two one-external cofaces, no F or high coface, and degree at least three. Every selected one-external chamber (omitted index i, label x) needs at least two outside rows (its only possible ridge of external size zero is its F-ridge). Thus its endpoint (i,x) belongs to the union of the endpoint sets of the selected two-external chambers: for chamber (P,E) these endpoints are P times E. In particular every index of I belongs to the union of the omitted pairs of those chambers. Every two-external chamber has at most two one-external ridges and needs a selected two-external ridge, so its omitted pair is contained in the omitted triple of such a row.

Two distinct high chambers would require at least five distinct exceptional ridges, since each needs at least three and they share at most one. Hence H<=1. A high row needs three high cofaces, so h=0. If H=1, all three exceptional rows are its two-external ridges and have the same omitted triple T (the chamber has exactly three external labels). All selected two-external chambers then have omitted pairs inside T. The endpoint dictionary forces I subset T, impossible. Thus H=0.

## Scalar profiles

Now l+t=3, A+B=9, B<=3t, A<=3+l. Hence B>=3+t and t>=2. The only profiles are t=2, B=5 or 6, and t=3, 6<=B<=9. Let U be the number of selected one-external rows (14-t) and S the number of selected one-external chambers (8+A=17-B).

With no high chamber, each two-external row (T,E) has all three two-external cofaces, indexed by the pairs of T with external pair E. Their union is precisely the set of selected two-external chambers. A chamber incident to m of these exceptional rows needs at least 3-m one-external ridges, each specified by its omitted pair and one label of its external pair. The endpoint dictionary gives the additional necessary condition S <= size of the union of the sets T times E over the t exceptional rows. This uses ALL selected one-external chambers, not just N.

## Two exceptional two-external rows

If B=5, the coface sets share one chamber, so they have the same external pair E and their omitted triples meet in two indices. Their union J has size four. All possible endpoints lie in J times E, at most eight, but S=12. Contradiction.

If B=6, the coface sets are disjoint. Each of the six chambers needs both one-external ridges. For triples T,K and pairs E,D the two six-row forced sets intersect in q=choose(|T intersect K|,2)*|E intersect D|, which is 0,1,or 3 (equal external pairs cannot share an omitted pair). If q=3 the triples coincide, contradicting I subset their three-index union. If q=1, the endpoint sets T times E and K times D intersect in exactly two endpoints, so their union has ten endpoints, fewer than S=11.

If q=0 the twelve forced rows exhaust U=12. Each row has exactly one selected two-external coface and therefore needs both possible one-external endpoints. Conversely all S=11 selected one-external chambers lie among these endpoints. Hence the endpoint union has exactly eleven elements, so its two six-element sets intersect in exactly one endpoint. Thus |T intersect K|=|E intersect D|=1. Let x be the common label. All x-neighbors on T union K are selected, every selected F-ridge index lies in that union, and every selected one-external x-row has both endpoints selected. As in the high-coverage signed certificate, restrict the signed boundary of F plus x to F and all selected x-neighbors. Each selected F-ridge and each selected x-row receives both cancellation terms; all other rows receive none. This gives a nonzero integral kernel vector (coefficient of F nonzero), contrary to nonsingularity.

## Three exceptional two-external rows

Here U=11. If there are precisely two external-pair types, the two rows of the same type have at most one shared coface, forcing at least nine distinct one-external ridges (four unshared chambers need both ridges, a shared chamber needs one; without a shared chamber the bound is twelve). The other type forces six ridges. These two forced sets can share at most three rows, since their labels intersect in at most one and the singleton triple has three pairs. Thus at least twelve rows are needed, contradiction.

If all three pair types differ, the three six-row forced sets have pairwise overlap at most three, and at most one whenever their omitted triples differ. If the triples do not all coincide, at least two of the three pairwise comparisons involve different triples, hence at least 18-(3+1+1)=13 rows are forced, contradiction. If all coincide then I would lie in their three-index union, impossible.

If all three external pairs agree, different two-external chambers have distinct omitted pairs, so the sum of their required one-external ridges is at least 3B-9: the total coface multiplicities are nine. Since U=11 and B>=6, necessarily B=6. The multiplicity-three case would make every other chamber multiplicity one (distinct triples share at most one pair), inconsistent with B=6 and total multiplicity nine. Thus there are three multiplicity-one and three multiplicity-two chambers. The three triples share a different pair for each pair of triples, so they lie in a four-set J: take the first two as abc,abd; a third triple sharing different pairs cannot contain an element outside abcd. All possible endpoints lie in J times the common external pair, at most eight, fewer than S=11. Contradiction.

## Result and verification boundary

Coverage eleven is excluded by the preceding ordinary mathematical proof, conditional on the incidence lemmas. Together with the earlier cases, degree-four coverage ten alone remains at order eighteen, along with the two nine-label cubic censuses. No determinant ceiling or original solution is asserted.

The checker enumerates ordered normalized two- and three-row families (new indices and labels named at first occurrence), forms exact coface/row/endpoint sets, and verifies the no-high classifications by necessary counts and the conditional signed-kernel configuration. It is not a physical census or a certificate of the signed geometry. The six Lean candidates prove supporting arithmetic only; native strict compilation, direct standard-axiom audits and standalone Node replay are pending.
