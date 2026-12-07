# Order seventeen: coverage ten, exclusion of two exceptional two-external rows

Ordinary mathematics conditional on the preceding physical incidence setup and the no-high-chamber theorem at d30e6892add4717a47653c8d091e869e329f2088. This is not a kernel proof of a physical determinant bound or the original. Let I be the four selected F-ridge indices and N the eight chosen one-external neighbors (two distinct external labels per index). Fix coverage c=10, with no high rows or chambers. The earlier scalar profiles give either t=2,l=1,B=5 or 6, or t=3,l=0,6<=B<=8. Here t counts exceptional two-external rows, l exceptional one-external rows and B selected two-external chambers. We exclude t=2.

## Coface geometry

Each two-external exceptional row is specified by an omitted triple T of F and external pair E. It has exactly three possible two-external cofaces, indexed by the three two-subsets of T, with the same E. All three are selected because its degree is at least three and no high chamber exists. Every selected two-external chamber belongs to at least one of these coface sets: it has at most two one-external ridges and requires degree three. A chamber belonging to just one exceptional row must have both one-external ridges selected; a chamber belonging to two exceptional rows needs at least one. Its two possible one-external ridges have the chamber's omitted pair and one of its two external labels.

There are exactly eleven selected one-external rows (ten covered and one exceptional). For any set J of omitted indices containing every omitted pair of a collection of forced rows, if a selected F-ridge index lies outside J, the two chosen neighbors there supply at least four distinct one-external rows not in that collection: each needs at least two outside incidences, these rows contain that index, and the two neighbors have distinct external labels. We repeatedly use this count.

A complete selected label x at all four indices in I gives the usual signed five-chamber kernel certificate provided every selected one-external row of label x meeting these chambers has both omitted indices in I. This follows by restricting the boundary of F+x to F and the four selected x-neighbors: each selected F-ridge and each incident one-external row has both signed terms, and rows with other external labels or at least two external labels meet none. The coefficient of F is nonzero. Thus for a nonsingular square each complete label must have a selected one-external row with exactly one omitted index in I (a dangling row for this complete label).

## B=5

The two exceptional rows are distinct. Their three-element coface sets intersect in exactly one chamber, so the external pair is the same E={x,y} and the omitted triples share precisely two indices. Write J for their four-element union. The four unshared chambers force eight distinct one-external rows, and the shared chamber forces at least one more, all with labels in E and omitted pairs in J. Let R be this set of at least nine forced rows; at most two of the eleven selected one-external rows lie outside R. The outside-index count above shows I subset J, hence I=J.

Any chosen neighbor whose label is not in E needs two rows outside R. There cannot be two such neighbors: their required two-element row sets would have to coincide (only two slots are available), whereas distinct chambers share at most one ridge. If there is one such neighbor, its two rows exhaust the complement of R. At least seven of the eight chosen neighbors have labels in E, so one of x,y is complete on I (each label occurs at most once per index). All rows of that complete label lie in R, because the two other rows have the outsider label. The five-chamber certificate makes the square singular.

If there is no outsider then both x,y are complete on I. For nonsingularity both need a dangling row, so the two distinct dangling rows exhaust the complement of R. All rows of R have both omitted indices in I and a label in E and hence meet N. Each of the dangling rows also meets N. Therefore every selected one-external row meets N, contradicting the exceptional one-external row. This excludes B=5.

## B=6

The two coface sets are disjoint. Every one of the six chambers forces both its one-external ridges. If the external pairs are equal, their omitted triples have no common pair (disjointness of chamber sets), and the twelve required ridges are distinct, impossible. If the external pairs are disjoint the twelve required ridges are also distinct. Thus the external pairs are distinct and meet in exactly one label x, say {x,y} and {x,z}. The required ridge sets overlap precisely at rows with label x and omitted pair in both omitted triples. They must overlap at least once, since there are only eleven one-external rows.

If the triples coincide, there are nine forced rows all on their common three-element omitted set. At least one selected index lies outside it and supplies four additional rows, contradicting eleven. Otherwise the triples share exactly two indices. Write them {a,b,c} and {a,b,d}. Their forced rows are exactly eleven: five x-rows on ab,ac,bc,ad,bd; three y-rows on ab,ac,bc; three z-rows on ab,ad,bd. These exhaust the selected one-external rows. The outside-index count shows I={a,b,c,d}.

Each x-row on ac,bc,ad,bd has exactly one selected two-external coface (the one in its own external-pair family; the other family omits no such pair). There are no high chambers. Thus its minimum degree three forces both of its possible one-external cofaces to be selected. In particular the four x-neighbors at a,b,c,d are all selected, whether chosen in N or not. All selected one-external x-rows have omitted pairs in I. The five-chamber signed kernel certificate therefore applies, again contradicting nonsingularity.

## Result and scope

Coverage ten now requires t=3,l=0 and 6<=B<=8. No order-seventeen sparse-pivot or determinant ceiling is yet claimed. The preceding cubic exclusion also has a finite computational dependence.

The attached exact local checker enumerates normalized pairs of distinct exceptional rows, all possible shared-chamber endpoint choices, and selected-index four-sets, testing the forced-row counts and the B=6 completion condition. It is not a physical matrix census. The accompanying Lean candidate proves abstract finite-set slot counting and coface-degree implications only; native strict compilation and direct axiom audits are pending.
