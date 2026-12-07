# Order seventeen: exclusion of the last three-row coverage-ten case

Scope: ordinary mathematics conditional on the physical incidence setup and the no-high-chamber theorem of d30e6892add4717a47653c8d091e869e329f2088, and the two-row exclusion cdcda7ebee144b62b4e955d6437c1d73a94e9523. No original theorem or kernel verification of the physical geometry is claimed. The cubic exclusion has a separate computational dependence.

There are exactly ten selected one-external rows U, all covered by the eight chosen one-external neighbors N (two at each of four selected indices I). There are three distinct exceptional two-external rows, each specified by an omitted triple T and external pair E. All three two-external cofaces of each exceptional row are selected. Every selected two-external chamber belongs to one or more of these three coface sets. Their union has cardinal B between 6 and 8. A chamber of multiplicity m has at least 3-m selected one-external endpoints (m=1,2,3). These endpoints are rows specified by its omitted pair and one of its external labels.

## Distinct external pairs

If the three external pairs are distinct, their coface sets are disjoint, giving B=9, impossible. If precisely two are equal, the two corresponding omitted triples are distinct and their coface sets meet in at most one chamber. Since B<=8 they must meet in exactly one. This family of five chambers forces at least nine distinct one-external endpoints: eight on unshared chambers and one on the shared chamber. The other family forces six distinct endpoints. The two external pairs intersect in at most one label and the second family uses just three omitted pairs; hence the two forced endpoint sets intersect in at most three rows. Their union has at least 9+6-3=12 rows, exceeding ten. Therefore all three external pairs are the same E={x,y}.

## Equal external pair

Let a,b,c count chambers of multiplicity one, two, three. Then a+b+c=B and a+2b+3c=9. Different chambers have different omitted pairs (the external pair is fixed), so their forced endpoint sets are disjoint. At least 2a+b=3B-9 rows are forced. The ten-row budget gives B=6 and at least nine forced rows.

If a chamber belongs to all three coface sets, the omitted triples all contain its omitted pair. Distinct triples share at most one pair, so no other chamber has multiplicity two. But the incidence equations with B=6 force b+2c=3, impossible when b=0. Thus c=0, b=3, a=3, and each pair of triples shares a different omitted pair.

The three omitted triples consequently lie in a four-element set J. To see this write the first two triples as abc and abd with c distinct from d. A third triple sharing two indices with each on distinct pairs cannot contain an element outside abcd: if it did, its remaining two indices would have to be the same common pair ab. Therefore its elements lie in abcd. The union J has size four.

Fix a set R of exactly nine forced endpoints, taking both from each of the three unshared chambers and one from each of the three shared chambers. All have omitted pairs inside J and labels in E. Since U has ten rows, at most one lies outside R. A selected index outside J would supply at least four distinct rows outside R (two required outside rows from each of its two different-label neighbors). Hence I=J. Any chosen neighbor with label outside E would require at least two distinct rows outside R. Therefore the chosen labels at every index are exactly x and y.

Both labels are now complete on I. As in the preceding signed five-chamber certificate, nonsingularity requires a selected dangling row of each label (exactly one omitted index in I); otherwise restricting the signed boundary of the simplex F plus that label gives a nonzero kernel vector. Both dangling rows are outside R and they are distinct, contradicting the single remaining slot.

## Conclusion

All coverage-ten profiles are excluded. Combined with the earlier degree-five, small-coverage, high-coverage and cubic arguments, this closes the order-seventeen minimum-degree-three nonsingular sparse-pivot obstruction, conditional on the preceding reductions and the cubic computational census. The determinant ceiling needs a separate audit of the full sparse-pivot induction and its base bounds. No unconditional root solution or verified physical theorem is claimed.

The attached exact checker independently enumerates ordered triples of omitted triples and external pairs modulo first-occurrence renaming. For each distinct exceptional-row triple it builds the forced coface union, enumerates minimal required endpoint choices and checks the residual classification and slot contradiction. It is a local abstract finite checker, not a physical matrix census. The Lean candidate proves five supporting counting implications only; native compile and fresh-import direct standard-axiom audits are pending.
